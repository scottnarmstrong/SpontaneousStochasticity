module

public import SpontaneousStochasticity.CutoffRegularity.EnergyTransfer
public import SpontaneousStochasticity.CutoffRegularity.SignedGrid
import SpontaneousStochasticity.CutoffRegularity.SignedEnergy
import SpontaneousStochasticity.CutoffRegularity.DepthProperties
import SpontaneousStochasticity.CutoffRegularity.Parameters
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Holdercut.Approximation
import SpontaneousStochasticity.Holdercut.Limit
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Sobolev.Foundations.H1Graph.Graph
import Homogenization.Sobolev.MatchedPair.ScaledPoincare

/-! # Strong convergence on clipped cubes in Appendix B

The solution satisfies the oscillation estimate on each grid before the
construction of the representative by limits of box means.
-/

public section

namespace SpontaneousStochasticity.Deductions.Boundary

open Homogenization MeasureTheory Filter Set
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open SpontaneousStochasticity.Gridholder
open Algsuperdiff.Section4.Support
open scoped ENNReal Topology

variable {d : ℕ}

private theorem oscillation_eq_l2 (Q : Set (Vec d))
    [IsFiniteMeasure (volumeMeasureOn Q)] (u : H1Function Q) :
    normalizedCubeOscillation Q u.toFun =
      ‖u.subAverage.toScalarL2‖ / Real.sqrt ((volume Q).toReal) := by
  rw [Homogenization.norm_toScalarL2_eq]
  have h : u.subAverage.toFun = fun x => u.toFun x - volumeAverage Q u.toFun := by
    funext x
    exact u.subAverage_apply x
  rw [h]
  exact Algsuperdiff.Section4.Support.normalizedL2On_eq_toReal_eLpNorm_div
    (h ▸ u.subAverage.memL2)

/-- Both the mean and the centered norm converge on any fixed open subdomain. -/
theorem tendsto_window {Q W : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn Q)]
    (ho : IsOpen W) (hw : W ⊆ Q) {u : H1Function Q} {v : ℕ → H1Function Q}
    (h : Tendsto (fun i => (v i).toScalarL2) atTop (𝓝 u.toScalarL2)) :
    Tendsto (fun i => volumeAverage W (v i).toFun) atTop (𝓝 (volumeAverage W u.toFun)) ∧
    Tendsto (fun i => normalizedCubeOscillation W (v i).toFun) atTop
      (𝓝 (normalizedCubeOscillation W u.toFun)) := by
  have hμ : volumeMeasureOn W ≤ volumeMeasureOn Q := Measure.restrict_mono hw le_rfl
  let : IsFiniteMeasure (volumeMeasureOn W) := isFiniteMeasure_of_le _ hμ
  have hle : volumeMeasureOn W ≤ (1 : ℝ≥0∞) • volumeMeasureOn Q := by
    simpa only [one_smul] using hμ
  let R : ScalarL2 Q →L[ℝ] ScalarL2 W := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  have he (w : H1Function Q) : R w.toScalarL2 = (w.restrict ho hw).toScalarL2 := by
    apply Lp.ext
    exact ((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle w.toScalarL2).trans
      (w.coeFn_toScalarL2.filter_mono (ae_mono hμ))).trans (w.restrict ho hw).coeFn_toScalarL2.symm
  have ht : Tendsto (fun i => ((v i).restrict ho hw).toScalarL2) atTop
      (𝓝 (u.restrict ho hw).toScalarL2) := by
    simp_rw [← he]
    exact (R.continuous.tendsto _).comp h
  refine ⟨H1Function.tendsto_integralAverage_of_tendsto_toScalarL2 ht, ?_⟩
  change Tendsto (fun i => normalizedCubeOscillation W ((v i).restrict ho hw).toFun)
    atTop (𝓝 (normalizedCubeOscillation W (u.restrict ho hw).toFun))
  simp only [oscillation_eq_l2]
  exact (H1Function.tendsto_toScalarL2_subAverage_of_tendsto_toScalarL2 ht).norm.div_const _

/-- Appendix B, Step 3. Fix a legal mesh, centre and scale before taking limits. -/
theorem grid_limit {m : ℤ} {y : Vec d} {V : Set (Vec d)} {α s K : ℝ} {X : ℕ}
    {u : H1Function (openCube y (3 ^ m))} {v : ℕ → H1Function (openCube y (3 ^ m))}
    {g : Vec d → Vec d}
    (h : Tendsto (fun i => (v i).toScalarL2) atTop (𝓝 u.toScalarL2))
    (hg : ∀ i, GridOscillation m y V (v i).toFun α X
      (K * holdercutEstimateDatum m y s (v i).toFun g)) :
    GridOscillation m y V u.toFun α X (K * holdercutEstimateDatum m y s u.toFun g) := by
  intro n hn z hz hzV hzQ k hnk hkm
  let Q := openCube y (3 ^ m)
  have hQ := Trace.trace_openCube_domain y (3 ^ m)
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  have hW := (Trace.trace_openCube_domain z ((3 : ℝ) ^ k)).isOpen.inter hQ.isOpen
  have hlocal := (tendsto_window hW inter_subset_right h).2
  have hglobal := (tendsto_window hQ.isOpen Subset.rfl h).2
  have hdatum : Tendsto (fun i => holdercutEstimateDatum m y s (v i).toFun g) atTop
      (𝓝 (holdercutEstimateDatum m y s u.toFun g)) := hglobal.add_const _
  exact le_of_tendsto_of_tendsto hlocal ((hdatum.const_mul K).mul_const _)
    (Eventually.of_forall fun i => hg i n hn z hz hzV hzQ k hnk hkm)

private theorem half_holder_dist {Q : Set (Vec d)} {g : Vec d → Vec d}
    (hg : holdercutDataSeminorm Q g < ∞) {x z : Vec d} (hx : x ∈ Q) (hz : z ∈ Q) :
    dist (g x) (g z) ≤ (holdercutDataSeminorm Q g).toReal * euclideanDist x z ^ (1 / 2 : ℝ) := by
  by_cases he : x = z
  · subst z
    rw [dist_self]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have hd : 0 < euclideanDist x z := by
    rw [euclideanDist_eq_norm_sub_ofVec, norm_pos_iff, sub_ne_zero]
    exact fun h => he (by
      simpa only [HilbertVec.toVec_ofVec] using congrArg HilbertVec.toVec h)
  have he₁ : ENNReal.ofReal (euclideanDist (g x) (g z) / euclideanDist x z ^ (1 / 2 : ℝ)) ≤
      holdercutDataSeminorm Q g := by
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le z (le_iSup_of_le hz
      (le_iSup_of_le he le_rfl))))
  have he₂ := ENNReal.toReal_mono hg.ne he₁
  rw [ENNReal.toReal_ofReal (div_nonneg (euclideanDist_nonneg _ _)
    (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))] at he₂
  rw [dist_eq_norm]
  exact ((HilbertVec.norm_le_norm_ofVec (g x - g z)).trans_eq
    (euclideanNorm_eq_norm_ofVec _).symm).trans
      ((div_le_iff₀ (Real.rpow_pos_of_pos hd _)).mp he₂)

private theorem half_holder_memVectorL2 {y : Vec d} {r : ℝ} (hr : 0 < r)
    {g : Vec d → Vec d} (hg : holdercutDataSeminorm (openCube y r) g < ∞) :
    MemVectorL2 (openCube y r) g := by
  let Q := openCube y r
  let H := (holdercutDataSeminorm Q g).toReal
  have hQ := Trace.trace_openCube_domain y r
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  have hy : y ∈ Q := by
    rw [show Q = openCube y r from rfl, openCube_eq_supBall y hr]
    exact Metric.mem_ball_self (half_pos hr)
  have hcont : ContinuousOn g Q := by
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hc : Continuous (fun z : Vec d => H * euclideanDist z x ^ (1 / 2 : ℝ)) := by
      simp only [euclideanDist_eq_norm_sub_ofVec]
      have hnorm := ((HilbertVec.continuousLinearEquivVec d).symm.continuous.sub
        (continuous_const : Continuous (fun _ : Vec d => HilbertVec.ofVec x))).norm
      exact continuous_const.mul (hnorm.rpow_const (by intro; right; norm_num))
    have hz : euclideanDist x x = 0 := by rw [euclideanDist_eq_norm_sub_ofVec, sub_self, norm_zero]
    have ht := hc.continuousAt.continuousWithinAt (s := Q) (x := x).tendsto
    simp only [hz, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at ht
    have hmem : ∀ᶠ z in 𝓝[Q] x, z ∈ Q := self_mem_nhdsWithin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => dist_nonneg)
      (hmem.mono fun z hzQ => half_holder_dist hg hzQ hx)
  refine MemLp.of_bound (hcont.aestronglyMeasurable hQ.isOpen.measurableSet)
    (H * ((d : ℝ) * (r / 2)) ^ (1 / 2 : ℝ) + ‖g y‖) ?_
  filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
  have hrel := half_holder_dist hg hx hy
  rw [dist_eq_norm] at hrel
  have hdist : dist x y ≤ r / 2 := by
    change x ∈ openCube y r at hx
    rw [openCube_eq_supBall y hr] at hx
    exact (Metric.mem_ball.mp hx).le
  have hcomp : euclideanDist x y ≤ (d : ℝ) * (r / 2) := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact (HilbertVec.norm_ofVec_le_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm] at hdist) (Nat.cast_nonneg _))
  exact (norm_le_norm_sub_add (g x) (g y)).trans (add_le_add
    (hrel.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hcomp (by norm_num)) ENNReal.toReal_nonneg)) le_rfl)

/-- Proposition B.3. The common finite-field grid bound passes to an
arbitrary Sobolev trace and to the limit of the recentered coefficients. -/
theorem holdercut_cutoff (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y : Vec d) (nu s α : ℝ), 0 < nu → 0 < s →
    α ∈ Ioo 0 1 → ∀ (X : ℕ) (K : ℝ), 1 ≤ K →
    ∀ (b : ℤ → CoeffField d) (bInf : CoeffField d) (c : ℤ → Mat d),
    (∀ L : Option ℤ, ∀ i j, Measurable ((openCube y (3 ^ m)).indicator (fun x => (L.elim bInf b) x i j))) →
    (∀ L : Option ℤ, ∀ x ∈ openCube y (3 ^ m),
      matTranspose ((L.elim bInf b) x) = -(L.elim bInf b) x) →
    (∀ L : Option ℤ, ∃ M : ℝ, ∀ x ∈ openCube y (3 ^ m),
      ‖HilbertVec.applyMat ((L.elim bInf b) x)‖ ≤ M) →
    (∀ l, matTranspose (c l) = -c l) →
    Tendsto (fun l : ℤ => eLpNormEssSup (fun x =>
      HilbertVec.applyMat (b l x - c l - bInf x)) (volume.restrict (openCube y (3 ^ m))))
        atTop (𝓝 0) →
    (∀ l : ℤ, m ≤ l → HoldercutGridBound m y nu s α X K (b l)) →
    ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
    ∀ (g : Vec d → Vec d), holdercutDataSeminorm (openCube y (3 ^ m)) g < ∞ →
    ∀ u : H1Function (openCube y (3 ^ m)),
    IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + (L.elim bInf b) x)
      (openCube y (3 ^ m)) u g →
    ∀ V : Set (Vec d), (V = openCube y (3 ^ (m - 1)) ∨
      (V = closure (openCube y (3 ^ m)) ∧ ∃ w : H10Function (openCube y (3 ^ m)),
        u = w.toH1Function)) →
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] u.toFun ∧
      ContinuousOn v V ∧
      (V = closure (openCube y (3 ^ m)) →
        ∀ x ∈ closure (openCube y (3 ^ m)) \ openCube y (3 ^ m), v x = 0) ∧
      ∀ x ∈ V, ∀ z ∈ V,
        (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
          C * K * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ α := by
  obtain ⟨C, hC, hreg⟩ := gridholder_regularity_step d
  let D : ℝ := (2 : ℝ) ^ (1 + (d : ℝ) / 2)
  refine ⟨C * D, by positivity, ?_⟩
  intro m y nu s α hnu hs hα X K hK b bInf c hMeas hSkew hBound hc hlim hgrid
    L hL g hg u hu V hV
  let Q := openCube y (3 ^ m)
  have hgL2 : MemVectorL2 Q g := half_holder_memVectorL2 (by positivity) hg
  obtain ⟨l, h, v, hl, _, hsm, hz, ht, hw, hval, _⟩ :=
    holdercut_approximation m y hnu b bInf c hMeas hSkew hBound hc hlim L hL g hgL2 u hu
  have hV' (i : ℕ) : V = openCube y (3 ^ (m - 1)) ∨
      (V = closure Q ∧ (h i).toFun = 0) :=
    hV.imp_right fun hclose => ⟨hclose.1, hz i hclose.2⟩
  have hosc : GridOscillation m y V u.toFun α X
      (D * K * holdercutEstimateDatum m y s u.toFun g) :=
    grid_limit hval fun i => holdercut_grid_normalization hs hK (hgrid (l i) (hl i))
      hg (hsm i) (ht i) (hw i) (hV' i)
  have hd : 0 ≤ holdercutEstimateDatum m y s u.toFun g :=
    add_nonneg (normalizedL2On_nonneg _ _) (by positivity)
  obtain ⟨f, hf, hcont, hbound⟩ := hreg m y V (hV.imp_right And.left) u.toFun u.memL2 α hα X
    (D * K * holdercutEstimateDatum m y s u.toFun g) (by positivity) hosc
  refine ⟨f, hf, hcont, ?_, fun x hx z hz => (hbound x hx z hz).trans_eq (by ring)⟩
  intro hVe
  rcases hV with hInner | ⟨_, w, hw⟩
  · have hdiam : (3 : ℝ) ^ (m - 1) < (3 : ℝ) ^ m :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hneq : openCube y (3 ^ (m - 1)) ≠ closure Q := by
      let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      let z : Vec d := fun j => y j + (3 : ℝ) ^ m / 2
      have hz : z ∈ closure Q := by
        rw [show Q = openCube y (3 ^ m) from rfl,
          closure_openCube_eq_supClosedBall y (by positivity), Metric.mem_closedBall,
          dist_pi_le_iff (by positivity)]
        intro j
        simp only [z, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ m / 2), le_refl]
      intro he
      have hin : z ∈ openCube y (3 ^ (m - 1)) := by rwa [he]
      have hz' := (hin i (mem_univ i)).2
      change y i + (3 : ℝ) ^ m / 2 < y i + (3 : ℝ) ^ (m - 1) / 2 at hz'
      linarith only [hz', hdiam]
    exact (hneq (hInner.symm.trans hVe)).elim
  · subst V
    subst u
    exact holdercut_zero_boundary w hcont hf

open SpontaneousStochasticity.Gauge SpontaneousStochasticity.Viscous
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

private theorem cutoff_smul_continuous {d : ℕ} (j : CutoffSample d) (s : ℝ) (L : ℤ) :
    Continuous (fun x => s • cutoff L j x) := by
  have h : Continuous (fun x : Vec d => cutoff L j x) :=
    continuous_matrix fun i k => continuous_cutoff_entry L j i k
  exact h.const_smul s

/-- Apply the deterministic cutoff proposition to the original finite shell
streams and the anchored infinite stream. The sign can be fixed to either
1 or −1 without changing the Hölder constant. -/
theorem holdercut_stream (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y : Vec d) (nu s α : ℝ), 0 < nu → 0 < s →
    α ∈ Ioo 0 1 → ∀ (X : ℕ) (K : ℝ), 1 ≤ K →
    ∀ {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (sign : ℝ),
    let b := fun (l : ℤ) x => sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x
    let bInf := fun x => sign • anchoredStream hgamma j x
    (∀ l : ℤ, m ≤ l → HoldercutGridBound m y nu s α X K (b l)) →
    ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
    ∀ (g : Vec d → Vec d), holdercutDataSeminorm (openCube y (3 ^ m)) g < ∞ →
    ∀ u : H1Function (openCube y (3 ^ m)),
    IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + (L.elim bInf b) x)
      (openCube y (3 ^ m)) u g →
    ∀ V : Set (Vec d), (V = openCube y (3 ^ (m - 1)) ∨
      (V = closure (openCube y (3 ^ m)) ∧ ∃ w : H10Function (openCube y (3 ^ m)),
        u = w.toH1Function)) →
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] u.toFun ∧
      ContinuousOn v V ∧
      (V = closure (openCube y (3 ^ m)) →
        ∀ x ∈ closure (openCube y (3 ^ m)) \ openCube y (3 ^ m), v x = 0) ∧
      ∀ x ∈ V, ∀ z ∈ V,
        (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
          C * K * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ α := by
  obtain ⟨C, hC, hdet⟩ := holdercut_cutoff d
  refine ⟨C, hC, ?_⟩
  intro m y nu s α hnu hs hα X K hK gamma hgamma j sign
  let b := fun (l : ℤ) x => sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x
  let bInf := fun x => sign • anchoredStream hgamma j x
  let c := fun l => sign • finiteShellIncrement j.1 0 l 0
  let Q := openCube y (3 ^ m)
  have hc : ∀ l, matTranspose (c l) = -c l := by
    intro l
    exact (Matrix.transpose_smul sign _).trans (by rw [finiteShellIncrement_skew, smul_neg])
  have hcont (L : Option ℤ) : Continuous (L.elim bInf b) := by
    cases L with
    | none => exact (anchoredStream_continuous hgamma j).const_smul sign
    | some L => exact cutoff_smul_continuous _ _ _
  have hmeas (L : Option ℤ) (i k : Fin d) : Measurable (fun x => (L.elim bInf b) x i k) :=
    ((hcont L).matrix_elem i k).measurable
  have hskew (L : Option ℤ) (x : Vec d) : matTranspose ((L.elim bInf b) x) = -(L.elim bInf b) x := by
    cases L with
    | none =>
      change matTranspose (sign • anchoredStream hgamma j x) = -(sign • anchoredStream hgamma j x)
      have hs' : (anchoredStream hgamma j x).transpose = -anchoredStream hgamma j x :=
        anchoredStream_skew hgamma j x
      rw [matTranspose, Matrix.transpose_smul, hs', smul_neg]
    | some l =>
      change matTranspose (sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x) =
        -(sign • cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x)
      have hs' : (cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x).transpose =
          -cutoff l (cutoffSampleOfOmegaReg hgamma.1 j) x :=
        cutoff_skew l (cutoffSampleOfOmegaReg hgamma.1 j) x
      rw [matTranspose, Matrix.transpose_smul, hs', smul_neg]
  have hQ := Trace.trace_openCube_domain y (3 ^ m)
  have hbound (L : Option ℤ) : ∃ M : ℝ, ∀ x ∈ Q, ‖HilbertVec.applyMat ((L.elim bInf b) x)‖ ≤ M := by
    have hcomp := hQ.isBoundedDomain.isBounded.isCompact_closure
    have hnorm := (holdercut_applyMat_uniformContinuous.continuous.comp (hcont L)).norm
    obtain ⟨M, hM⟩ := hcomp.bddAbove_image hnorm.continuousOn
    exact ⟨M, fun x hx => hM (mem_image_of_mem _ (subset_closure hx))⟩
  have hlim := holdercut_anchored hgamma j sign hQ.isOpen.measurableSet hQ.isBoundedDomain.isBounded
  exact hdet m y nu s α hnu hs hα X K hK b bInf c
    (fun L i k => (hmeas L i k).indicator hQ.isOpen.measurableSet)
    (fun L x _ => hskew L x) hbound hc hlim

open SpontaneousStochasticity.CutoffRegularity
open Homogenization MeasureTheory Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Holdercut
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

/-- Propositions 2.2 and 3.11. The integer added to the scale separation is chosen
before the constant in the nondegeneracy assumption. The Hölder estimate gives a
continuous representative on the selected region, and the same constants bound
the energy on every clipped cube. -/
theorem cutoffRegularity (d : ℕ) [NeZero d] :
    ∃ kC : ℕ, 11 ≤ kC ∧ ∀ cstar : ℝ, 0 < cstar →
    ∃ C1 Creg gamma0 : ℝ, 2 ≤ C1 ∧ 1 ≤ Creg ∧
      0 < gamma0 ∧ ∃ hgamma0 : gamma0 ≤ 1 / 32, Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P) (hgamma : gamma ≤ gamma0)
        (m : ℤ) (y : Vec d) (nu : {v : ℝ // 0 < v}) (alpha : ℝ),
        0 < alpha → alpha ≤ 1 - Creg * Real.sqrt gamma →
          let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 :=
            ⟨(CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos,
              hgamma.trans hgamma0⟩
          let X := literalCutoffDepth hP nu C1 alpha kC m
          let E := literalCutoffDepthEvent hP nu C1 alpha m y
          let Q := openCube y (3 ^ m)
          let Q' := openCube y (3 ^ (m - 1))
          let s := (effectiveDiffusivity P hP m nu : ℝ)
          MeasurableSet E ∧ P.toMeasure E = 1 ∧ Measurable (X y) ∧
            (∀ v j, X (y + v) j = X y (ShellField.translateSequence v j)) ∧
            (∀ N : ℕ, P.toMeasure {j | N ≤ X y j} ≤
              ENNReal.ofReal (Creg * Real.exp
                (-((1 - alpha) ^ 2 * ((N : ℝ) - Creg)) / (Creg * gamma)))) ∧
            ∀ᵐ j ∂P.toMeasure, j ∈ E ∧ ∃ hj : j ∈ OmegaReg d gamma,
              ∀ sign : Bool, ∀ L : Option ℤ, (∀ l ∈ L, m ≤ l) →
                let b := fun (l : ℤ) x => (if sign then (1 : ℝ) else -1) •
                  Cutoff.cutoff l (Gauge.cutoffSampleOfOmegaReg hg.1 ⟨j, hj⟩) x
                let bInf := fun x => (if sign then (1 : ℝ) else -1) • anchoredStream hg ⟨j, hj⟩ x
                ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
                  ∀ u : H1Function Q,
                    IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) + (L.elim bInf b) x)
                      Q u g →
                    ∀ V : Set (Vec d), (V = Q' ∨ (V = closure Q ∧
                      ∃ w : H10Function Q, u = w.toH1Function)) →
                      (∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ Q)] u.toFun ∧
                        ContinuousOn v V ∧
                        (V = closure Q → ∀ x ∈ closure Q \ Q, v x = 0) ∧
                        ∀ x ∈ V, ∀ z ∈ V,
                          (3 : ℝ) ^ (alpha * (m : ℝ)) * |v x - v z| ≤
                            Creg * (3 : ℝ) ^ ((1 - alpha) * (X y j : ℝ) / 2) *
                              holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ alpha) ∧
                      ∀ x ∈ V ∩ Q, ∀ n : ℤ, n ≤ m - (X y j : ℤ) →
                        let f := fun w => Real.sqrt (vecNormSq (u.grad w))
                        Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ m) (3 ^ n)) f ≤
                          Creg * (3 : ℝ) ^ ((1 - alpha) * ((m : ℝ) - n)) *
                            (Real.sqrt nu * normalizedL2On Q f +
                              (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) *
                                (holdercutDataSeminorm Q g).toReal) := by
  obtain ⟨F, K, kFloor, hF, hK, _, hgrid⟩ := literalCutoff_grid d
  obtain ⟨k0, kC, Cex, Cm, δ0, hkFloor, hk0, hkdef, _, hCm, hδ0, _, _⟩ :=
    cutoff_stepOne_numerical d kFloor
  have hk0kC : k0 ≤ kC := by rw [hkdef]; exact le_max_left _ _
  have hkC := hk0.trans hk0kC
  refine ⟨kC, hkC, ?_⟩
  intro cstar hcs
  obtain ⟨C1, CE, gE, _, hC1, hCE, hgE, henergy⟩ :=
    literalCutoff_finite_energy d cstar hcs (max F δ0⁻¹)
  have hC1F : F ≤ C1 := (le_max_left _ _).trans hC1
  have hC1two : 2 ≤ C1 := hF.trans hC1F
  obtain ⟨Ctail, hCtail, hdepth⟩ := literalCutoffDepth_properties d cstar hcs kC hkC C1 hC1two
  obtain ⟨CH, _, hholder⟩ := holdercut_stream d
  let Ca := cutoffStepOneAlphaCoeff Cm * C1 / cstar
  let Creg := max (max 1 Ca) (max Ctail (max CE (CH * K)))
  have hCreg : 1 ≤ Creg := (le_max_left _ _).trans (le_max_left _ _)
  have hCa : Ca ≤ Creg := (le_max_right _ _).trans (le_max_left _ _)
  have hCrpos : 0 < Creg := zero_lt_one.trans_le hCreg
  obtain ⟨gA, hgA, _, _⟩ := cutoff_stepOne_admitted hCm hcs hC1two hδ0
    ((le_max_right _ _).trans hC1) hCreg hCa
  obtain ⟨gD, hgD, hgD32, hcap, hdepth⟩ :=
    hdepth Creg ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨gG, hgG, hgrid⟩ := hgrid C1 hC1F cstar Creg hcs hCrpos
  let gamma0 := min gD (min gA (min gE gG))
  have hg0D : gamma0 ≤ gD := min_le_left _ _
  have hg0E : gamma0 ≤ gE := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg0G : gamma0 ≤ gG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C1, Creg, gamma0, hC1two, hCreg, lt_min hgD (lt_min hgA (lt_min hgE hgG)),
    hg0D.trans hgD32, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg0D) hCrpos.le).trans hcap, ?_⟩
  intro gamma P hP hγ m y nu alpha hα hα1 hg X E Q Q' s
  obtain ⟨hEm, hE, hX, hcov, htail⟩ := hdepth hP (hγ.trans hg0D) nu alpha hα hα1 m y
  refine ⟨hEm, hE, hX, hcov, htail, ?_⟩
  have hGrid := hgrid hP (hγ.trans hg0G) nu alpha hα hα1 kC (hkFloor.trans hk0kC) m y hE
  have hEnergy := henergy hP (hγ.trans hg0E) nu alpha hα
    (by simpa only [one_mul] using alphaRange_of_mono_const hCreg hα1) kC hkC m y hE
  have hfull : ∀ᵐ j ∂P.toMeasure, j ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hE
  filter_upwards [hfull, hGrid, hEnergy] with j hjE hG hEn
  obtain ⟨hj, hG⟩ := hG
  obtain ⟨_, hEn⟩ := hEn
  refine ⟨hjE, hj, ?_⟩
  intro sign L hL b bInf g hgh u hu V hV
  have hs : 0 < s := (effectiveDiffusivity P hP m nu).2
  have halpha : alpha < 1 := by
    have := mul_pos hCrpos (Real.sqrt_pos.mpr hg.1)
    linarith only [this, hα1]
  have hHK : CH * K ≤ Creg := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hEC : CE ≤ Creg := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  constructor
  · obtain ⟨v, hval, hcont, hz, hH⟩ :=
      hholder m y nu s alpha nu.2 hs ⟨hα, halpha⟩ (X y j) K hK
        hg ⟨j, hj⟩ (if sign then (1 : ℝ) else -1) (hG sign) L hL g hgh u hu V hV
    refine ⟨v, hval, hcont, hz, fun x hx z hz' => (hH x hx z hz').trans ?_⟩
    have hdatum : 0 ≤ holdercutEstimateDatum m y s u.toFun g := by
      unfold holdercutEstimateDatum
      exact add_nonneg (normalizedL2On_nonneg _ _) (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr hs.le) (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg)
    gcongr
    exact Real.rpow_nonneg (euclideanDist_nonneg _ _) _
  · intro x hx n hn f
    have hx' : x ∈ Q' ∨ ∃ w : H10Function Q, u = w.toH1Function := by
      rcases hV with hv | ⟨_, hw⟩
      · exact Or.inl (hv ▸ hx.1)
      · exact Or.inr hw
    have he := cutoff_energy_transfer hg ⟨j, hj⟩ m y nu s alpha CE nu.2 (X y j)
      (if sign then (1 : ℝ) else -1) g hgh (fun l hl => hEn sign l hl g hgh) L hL u hu x hx.2 hx' n hn
    refine he.trans ?_
    have hdata : 0 ≤ Real.sqrt nu * normalizedL2On Q f +
        (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEC (Real.rpow_nonneg (by norm_num) _)) hdata

end SpontaneousStochasticity.Deductions.Boundary
