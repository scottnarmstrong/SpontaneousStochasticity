module

public import SpontaneousStochasticity.Holdercut.Coefficients
public import SpontaneousStochasticity.Holdercut.Weak
import SpontaneousStochasticity.Holdercut.SmoothData
import SpontaneousStochasticity.Holdercut.Energy
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Sobolev.MatchedPair.Core
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.Basic

/-! # Strong approximation by smooth-data solutions at finite cutoffs -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Filter Set
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open scoped ENNReal Topology

variable {d : ℕ} {Q : Set (Vec d)}

private theorem gradient_sub (f u : H1Function Q) :
    (f - u).gradToHilbertVectorL2 = f.gradToHilbertVectorL2 - u.gradToHilbertVectorL2 := by
  rw [sub_eq_add_neg, H1Function.gradToHilbertVectorL2_add, ← neg_one_smul ℝ u,
    H1Function.gradToHilbertVectorL2_smul, neg_one_smul, ← sub_eq_add_neg]

private theorem norms_of_smooth_approximation (u : H1Function Q) (f : ℕ → H1Function Q)
    (hf : Tendsto (fun n => eLpNorm ((f n).toFun - u.toFun) 2 (volume.restrict Q)) atTop (𝓝 0))
    (hg : ∀ i : Fin d, Tendsto (fun n => eLpNorm
      (fun x => (f n).grad x i - u.grad x i) 2 (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(f n - u).toScalarL2‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖(f n - u).gradToHilbertVectorL2‖) atTop (𝓝 0) := by
  have ht (i : Fin d) : Tendsto (fun n => ‖(f n - u).gradCoordToScalarL2 i‖) atTop (𝓝 0) := by
    simp only [Homogenization.norm_gradCoordToScalarL2_eq, H1Function.sub_grad, Pi.sub_apply]
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hg i)
  have hsum : Tendsto (fun n => (f n - u).gradientCoordL2NormSum) atTop (𝓝 0) := by
    simpa only [H1Function.gradientCoordL2NormSum, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => ht i)
  refine ⟨?_, ?_⟩
  · simp only [Homogenization.norm_toScalarL2_eq, H1Function.sub_toFun]
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hf
  · have hh := hsum.const_mul (d : ℝ)
    rw [mul_zero] at hh
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (f n - u).norm_gradToHilbertVectorL2_le.trans (mul_le_mul_of_nonneg_left
        (f n - u).norm_gradToVectorL2_le_gradientCoordL2NormSum (Nat.cast_nonneg _))) hh

private theorem smooth_lifts {y : Vec d} {r : ℝ} (hr : 0 < r)
    (u : H1Function (openCube y r)) :
    ∃ f : ℕ → H1Function (openCube y r),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i).toFun) ∧
      (∀ i, (∃ w : H10Function (openCube y r), u = w.toH1Function) →
        ∃ w : H10Function (openCube y r), f i = w.toH1Function) ∧
      Tendsto (fun i => ‖(f i - u).toScalarL2‖) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖(f i - u).gradToHilbertVectorL2‖) atTop (𝓝 0) := by
  by_cases hz : ∃ w : H10Function (openCube y r), u = w.toH1Function
  · obtain ⟨w, rfl⟩ := hz
    let F (i : ℕ) := H10Function.ofContDiff
      (Trace.trace_openCube_domain y r).isOpen (w.approx_smooth i)
      (w.approx_hasCompactSupport i) (w.approx_support_subset i)
    exact ⟨fun i => (F i).toH1Function, w.approx_smooth, fun i _ => ⟨F i, rfl⟩,
      norms_of_smooth_approximation w.toH1Function (fun i => (F i).toH1Function)
        w.tendsto_approx w.tendsto_approx_grad⟩
  · obtain ⟨f, hsm, hv, hg⟩ := holdercut_smooth_data hr u
    exact ⟨f, hsm, fun _ h => (hz h).elim, norms_of_smooth_approximation u f hv hg⟩

private theorem h1_eq_add_of_trace {u h : H1Function Q} {w : H10Function Q}
    (hv : ∀ x, u.toFun x = h.toFun x + w.toH1Function.toFun x)
    (hg : ∀ x, u.grad x = h.grad x + w.toH1Function.grad x) :
    u = h + w.toH1Function :=
  H1Function.ext (funext hv) (funext hg)

private theorem operator_error {a b : CoeffField d}
    (h : eLpNormEssSup (fun x => HilbertVec.applyMat (a x - b x)) (volume.restrict Q) < ∞) :
    ∀ᵐ x ∂volume.restrict Q,
      ‖HilbertVec.applyMat (a x - b x)‖ ≤
        (eLpNormEssSup (fun x => HilbertVec.applyMat (a x - b x)) (volume.restrict Q)).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := fun x => HilbertVec.applyMat (a x - b x))
    (μ := volume.restrict Q)] with x hx
  simpa only [toReal_enorm] using ENNReal.toReal_mono h.ne hx

private theorem viscous_operator_bound {nu : ℝ} (hnu : 0 ≤ nu) (k : Mat d) :
    ‖HilbertVec.applyMat (nu • (1 : Mat d) + k)‖ ≤ nu + ‖HilbertVec.applyMat k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h : HilbertVec.applyMat (nu • (1 : Mat d) + k) x = nu • x + HilbertVec.applyMat k x := by
    simp only [HilbertVec.applyMat_apply, add_matVecMul, matVecMul_smul_one]
    change HilbertVec.ofVecL d (nu • x.toVec + matVecMul k x.toVec) = _
    rw [map_add, map_smul, show HilbertVec.ofVecL d x.toVec = x from HilbertVec.ofVec_toVec x]
    rfl
  rw [h, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnu])
    ((HilbertVec.applyMat k).le_opNorm x))

/-- The energy inequality for the approximation, with the essential
operator norms of the skew coefficient and its difference from the target. -/
theorem holdercut_approximation_energy_exact {nu Lam Lam' : ℝ} (hnu : 0 < nu)
    {k b : CoeffField d}
    (hskew : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (ha : IsEllipticFieldOn nu Lam Q (fun x => nu • (1 : Mat d) + k x))
    (hb : IsEllipticFieldOn nu Lam' Q (fun x => nu • (1 : Mat d) + b x))
    (hk : eLpNormEssSup (fun x => HilbertVec.applyMat (k x)) (volume.restrict Q) < ∞)
    (he : eLpNormEssSup (fun x => HilbertVec.applyMat (k x - b x)) (volume.restrict Q) < ∞)
    {g : Vec d → Vec d} {u v f : H1Function Q} {w : H10Function Q}
    (hv : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + k x) Q v g)
    (hu : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b x) Q u g)
    (hw : ∀ x, v.grad x = f.grad x + w.toH1Function.grad x) :
    nu * ‖w.toH1Function.gradToHilbertVectorL2‖ ≤
      (nu + (eLpNormEssSup (fun x => HilbertVec.applyMat (k x)) (volume.restrict Q)).toReal) *
        ‖(f - u).gradToHilbertVectorL2‖ +
      (eLpNormEssSup (fun x => HilbertVec.applyMat (k x - b x)) (volume.restrict Q)).toReal *
        ‖u.gradToHilbertVectorL2‖ := by
  have hk' : ∀ᵐ x ∂volume.restrict Q,
      ‖HilbertVec.applyMat (nu • (1 : Mat d) + k x)‖ ≤
        nu + (eLpNormEssSup (fun y => HilbertVec.applyMat (k y)) (volume.restrict Q)).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => HilbertVec.applyMat (k x))
      (μ := volume.restrict Q)] with x hx
    refine (viscous_operator_bound hnu.le (k x)).trans (add_le_add le_rfl ?_)
    simpa only [toReal_enorm] using ENNReal.toReal_mono hk.ne hx
  have hdiff : ∀ᵐ x ∂volume.restrict Q,
      ‖HilbertVec.applyMat ((nu • (1 : Mat d) + k x) - (nu • (1 : Mat d) + b x))‖ ≤
        (eLpNormEssSup (fun x => HilbertVec.applyMat (k x - b x)) (volume.restrict Q)).toReal := by
    simpa only [add_sub_add_left_eq_sub] using operator_error (a := k) (b := b) he
  exact holdercut_approximation_energy hnu (by positivity) ENNReal.toReal_nonneg
    hskew ha hb hk' hdiff hv hu hw

private theorem approximation_convergence [NeZero d] {y : Vec d} {r nu : ℝ}
    (hnu : 0 < nu)
    {k : ℕ → CoeffField d} {b : CoeffField d}
    (hskew : ∀ i, ∀ᵐ x ∂volume.restrict (openCube y r), matTranspose (k i x) = -k i x)
    {Lam : ℕ → ℝ} {M : ℝ}
    (ha : ∀ i, IsEllipticFieldOn nu (Lam i) (openCube y r)
      (fun x => nu • (1 : Mat d) + k i x))
    (hb : IsEllipticFieldOn nu M (openCube y r) b)
    (hlim : Tendsto (fun i => eLpNormEssSup
      (fun x => HilbertVec.applyMat (nu • (1 : Mat d) + k i x - b x))
        (volume.restrict (openCube y r))) atTop (𝓝 0))
    {u : H1Function (openCube y r)} {v f : ℕ → H1Function (openCube y r)}
    (ww : ℕ → H10Function (openCube y r)) (hw : ∀ i, v i = f i + (ww i).toH1Function)
    {g : Vec d → Vec d}
    (hv : ∀ i, IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + k i x)
      (openCube y r) (v i) g)
    (hu : IsDivFormWeakSolutionOn b (openCube y r) u g)
    (hf : Tendsto (fun i => ‖(f i - u).toScalarL2‖) atTop (𝓝 0))
    (hg : Tendsto (fun i => ‖(f i - u).gradToHilbertVectorL2‖) atTop (𝓝 0)) :
    Tendsto (fun i => (v i).toScalarL2) atTop (𝓝 u.toScalarL2) ∧
      Tendsto (fun i => (v i).gradToHilbertVectorL2) atTop (𝓝 u.gradToHilbertVectorL2) := by
  let Q := openCube y r
  let a i := fun x => nu • (1 : Mat d) + k i x
  let e (i : ℕ) := eLpNormEssSup (fun x => HilbertVec.applyMat (a i x - b x)) (volume.restrict Q)
  let ε (i : ℕ) := (e i).toReal
  let B : ℝ := max M 0 + 1
  have hε : Tendsto ε atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  have hM : ∀ᵐ x ∂volume.restrict Q, ‖HilbertVec.applyMat (b x)‖ ≤ M :=
    (ae_restrict_mem (Trace.trace_openCube_domain y r).isOpen.measurableSet).mono fun x hx =>
      HilbertVec.opNorm_applyMat_le_of_isEllipticMatrix (hb.2 x hx)
  have henergy : ∀ᶠ i in atTop, nu * ‖(ww i).toH1Function.gradToHilbertVectorL2‖ ≤
      B * ‖(f i - u).gradToHilbertVectorL2‖ + ε i * ‖u.gradToHilbertVectorL2‖ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with i hi
    have hfin : e i < ∞ := hi.trans ENNReal.one_lt_top
    have hdiff := operator_error (a := a i) (b := b) hfin
    have hB : ∀ᵐ x ∂volume.restrict Q, ‖HilbertVec.applyMat (a i x)‖ ≤ B := by
      filter_upwards [hdiff, hM] with x hx hxM
      have hsmall : ε i ≤ 1 := by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hi.le
      calc
        _ ≤ ‖HilbertVec.applyMat (a i x - b x)‖ + ‖HilbertVec.applyMat (b x)‖ := by
          rw [holdercut_applyMat_sub]
          exact norm_le_norm_sub_add _ _
        _ ≤ B := add_le_add (hx.trans hsmall) (hxM.trans (le_max_left ..)) |>.trans_eq (add_comm ..)
    exact holdercut_approximation_energy hnu (by dsimp [B]; positivity) ENNReal.toReal_nonneg
      (hskew i) (ha i) hb hB hdiff (hv i) hu (fun x => by rw [hw i]; rfl)
  have hgrad : Tendsto (fun i => ‖(ww i).toH1Function.gradToHilbertVectorL2‖) atTop (𝓝 0) := by
    have hR := ((hg.const_mul B).add (hε.mul_const ‖u.gradToHilbertVectorL2‖)).div_const nu
    simp only [mul_zero, zero_mul, add_zero, zero_div] at hR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    exact henergy.mono fun i hi => (le_div_iff₀ hnu).2 (by simpa only [mul_comm _ nu] using hi)
  obtain ⟨P, _, hP⟩ := ZeroTraceSobolev.exists_poincare_constant (Trace.trace_openCube_domain y r)
  have hval : Tendsto (fun i => ‖(ww i).toH1Function.toScalarL2‖) atTop (𝓝 0) := by
    have hPG := hgrad.const_mul P
    rw [mul_zero] at hPG
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hPG
    simpa only [ZeroTraceSobolev.toL2_ofH10Function, ZeroTraceSobolev.gradient_ofH10Function]
      using hP (ZeroTraceSobolev.ofH10Function (ww i))
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := hf.add hval
    rw [add_zero] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
    rw [hw i, H1Function.toScalarL2_add, toScalarL2_sub, add_sub_right_comm]
    exact norm_add_le _ _
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := hg.add hgrad
    rw [add_zero] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) ht
    rw [hw i, H1Function.gradToHilbertVectorL2_add, gradient_sub, add_sub_right_comm]
    exact norm_add_le _ _

/-- Smooth-data approximation at every cutoff, including the anchored limit.
The exact finite cutoff is retained when the target cutoff is finite. -/
theorem holdercut_approximation [NeZero d] (m : ℤ) (y : Vec d) {nu : ℝ} (hnu : 0 < nu)
    (b : ℤ → CoeffField d) (bInf : CoeffField d) (c : ℤ → Mat d)
    (hMeas : ∀ L : Option ℤ, ∀ i j, Measurable ((openCube y (3 ^ m)).indicator (fun x => (L.elim bInf b) x i j)))
    (hSkew : ∀ L : Option ℤ, ∀ x ∈ openCube y (3 ^ m),
      matTranspose ((L.elim bInf b) x) = -(L.elim bInf b) x)
    (hBound : ∀ L : Option ℤ, ∃ M : ℝ, ∀ x ∈ openCube y (3 ^ m),
      ‖HilbertVec.applyMat ((L.elim bInf b) x)‖ ≤ M)
    (hc : ∀ l, matTranspose (c l) = -c l)
    (hlimit : Tendsto (fun l : ℤ => eLpNormEssSup (fun x =>
      HilbertVec.applyMat (b l x - c l - bInf x)) (volume.restrict (openCube y (3 ^ m))))
        atTop (𝓝 0))
    (L : Option ℤ) (hL : ∀ l ∈ L, m ≤ l)
    (g : Vec d → Vec d) (hg : MemVectorL2 (openCube y (3 ^ m)) g)
    (u : H1Function (openCube y (3 ^ m)))
    (hu : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + (L.elim bInf b) x)
      (openCube y (3 ^ m)) u g) :
    ∃ (l : ℕ → ℤ) (h v : ℕ → H1Function (openCube y (3 ^ m))),
      (∀ i, m ≤ l i) ∧ (∀ j ∈ L, ∀ i, l i = j) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i).toFun) ∧
      (∀ i, (∃ w : H10Function (openCube y (3 ^ m)), u = w.toH1Function) → (h i).toFun = 0) ∧
      (∀ i, HasZeroTraceDifferenceOn (openCube y (3 ^ m)) (v i) (h i)) ∧
      (∀ i, IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b (l i) x)
        (openCube y (3 ^ m)) (v i) g) ∧
      Tendsto (fun i => (v i).toScalarL2) atTop (𝓝 u.toScalarL2) ∧
      Tendsto (fun i => (v i).gradToHilbertVectorL2) atTop (𝓝 u.gradToHilbertVectorL2) := by
  classical
  let Q := openCube y (3 ^ m)
  have hQ := (Trace.trace_openCube_domain y (3 ^ m)).isOpen.measurableSet
  have hr : 0 < (3 : ℝ) ^ m := by positivity
  obtain ⟨l, k, hl, hsame, hk, hklim⟩ := holdercut_coefficient_approximation m b bInf c hc hlimit L hL
  let K i x := b (l i) x - k i
  let a i x := nu • (1 : Mat d) + K i x
  let aL x := nu • (1 : Mat d) + (L.elim bInf b) x
  have hKs (i : ℕ) (x : Vec d) (hx : x ∈ Q) : matTranspose (K i x) = - K i x := by
    have hb' : (b (l i) x).transpose = -b (l i) x := hSkew (some (l i)) x hx
    have hk' : (k i).transpose = -k i := hk i
    change (b (l i) x - k i).transpose = -(b (l i) x - k i)
    rw [Matrix.transpose_sub, hb', hk']
    abel
  have hEll (i : ℕ) : ∃ Lam, IsEllipticFieldOn nu Lam Q (a i) := by
    obtain ⟨B, hB⟩ := hBound (some (l i))
    have hmk (p q : Fin d) : Measurable (Q.indicator (fun x => K i x p q)) := by
      have hconst : Measurable (Q.indicator (fun _ : Vec d => k i p q)) :=
        measurable_const.indicator hQ
      convert (hMeas (some (l i)) p q).sub hconst using 1
      funext x
      by_cases hx : x ∈ openCube y (3 ^ m) <;> simp [Q, hx, K]
    refine ⟨_, holdercut_elliptic (B := B + ‖HilbertVec.applyMat (k i)‖) hQ hnu
      hmk (hKs i) ?_⟩
    intro x hx
    rw [show K i x = b (l i) x - k i from rfl, holdercut_applyMat_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hB x hx) le_rfl)
  choose Lam hLam using hEll
  obtain ⟨B, hB⟩ := hBound L
  have hEllL := holdercut_elliptic hQ hnu (hMeas L) (hSkew L) hB
  obtain ⟨f, hfsm, hfzero, hfv, hfg⟩ := smooth_lifts hr u
  have hvExists i := holdercut_weak_exists_unique hr (hLam i) (f i) hg
  choose v htrace hv _ using hvExists
  choose w hwf hwg using htrace
  have hw (i : ℕ) : v i = f i + (w i).toH1Function := h1_eq_add_of_trace (hwf i) (hwg i)
  have hlim : Tendsto (fun i => eLpNormEssSup
      (fun x => HilbertVec.applyMat (a i x - aL x)) (volume.restrict Q)) atTop (𝓝 0) := by
    simpa only [a, aL, add_sub_add_left_eq_sub, K] using hklim
  obtain ⟨hvval, hvgrad⟩ := approximation_convergence hnu
    (fun i => (ae_restrict_mem hQ).mono (hKs i)) hLam hEllL hlim w hw hv hu hfv hfg
  have hwEq i : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b (l i) x) Q (v i) g := by
    apply (holdercut_weak_sub_skew (hk i)).mp
    simpa only [a, K, add_sub_assoc] using hv i
  by_cases hz : ∃ w : H10Function Q, u = w.toH1Function
  · refine ⟨l, fun _ => 0, v, hl, hsame, fun _ => contDiff_const, fun _ _ => rfl,
      ?_, hwEq, hvval, hvgrad⟩
    intro i
    obtain ⟨w₀, hw₀⟩ := hfzero i hz
    refine ⟨w₀ + w i, fun x => ?_, fun x => ?_⟩
    · rw [hw i, hw₀]
      change _ = 0 + _
      rw [zero_add]
      rfl
    · rw [hw i, hw₀]
      change _ = 0 + _
      rw [zero_add]
      rfl
  · exact ⟨l, f, v, hl, hsame, hfsm, fun _ h => (hz h).elim,
      fun i => ⟨w i, hwf i, hwg i⟩, hwEq, hvval, hvgrad⟩

end SpontaneousStochasticity.Holdercut
