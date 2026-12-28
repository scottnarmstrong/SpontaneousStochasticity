module

public import SpontaneousStochasticity.Depth.Domination
import SpontaneousStochasticity.Holdercut.Approximation
import SpontaneousStochasticity.Holdercut.Limit
import SpontaneousStochasticity.Trace.Density
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier
import SpontaneousStochasticity.CutoffRegularity.EnergyNorm

/-! # Closedness of the local test under uniform skew coefficient limits -/

public section

namespace SpontaneousStochasticity.Depth

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Filter
open CutoffRegularity Holdercut Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open SpontaneousStochasticity.Classical DivergenceFormProcess.Form
open scoped ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem depth_load_memVectorL2 {j : ℤ} {y : Vec d} {g : Vec d → Vec d}
    (hg : holdercutDataSeminorm (openCube y (3 ^ j)) g < ∞) :
    MemVectorL2 (openCube y (3 ^ j)) g := by
  let Q := openCube y (3 ^ j)
  let H := (holdercutDataSeminorm Q g).toReal
  have hQ := Trace.trace_openCube_domain y (3 ^ j)
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  have hy : y ∈ Q := by
    change y ∈ openCube y (3 ^ j)
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hdist {x z : Vec d} (hx : x ∈ Q) (hz : z ∈ Q) :
      dist (g x) (g z) ≤ H * euclideanDist x z ^ (1 / 2 : ℝ) := by
    by_cases h : x = z
    · subst z
      rw [dist_self]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
    have hle : ENNReal.ofReal (euclideanDist (g x) (g z) /
        euclideanDist x z ^ (1 / 2 : ℝ)) ≤ holdercutDataSeminorm Q g :=
      le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le z (le_iSup_of_le hz
        (le_iSup_of_le h le_rfl))))
    have hp : 0 < euclideanDist x z := by
      rw [euclideanDist_eq_norm_sub_ofVec]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun he => h (congrArg HilbertVec.toVec he))
    have ht := ENNReal.toReal_mono hg.ne hle
    rw [ENNReal.toReal_ofReal (div_nonneg (euclideanDist_nonneg _ _) (by positivity))] at ht
    have hcomp : dist (g x) (g z) ≤ euclideanDist (g x) (g z) := by
      rw [dist_eq_norm, euclideanDist]
      have he (v : Vec d) : euclideanNorm v = vecNorm v := by
        rw [← sq_eq_sq₀ (euclideanNorm_nonneg _) (vecNorm_nonneg _),
          euclideanNorm_sq, vecNorm_sq_eq_vecNormSq]
      rw [he]
      exact ShellField.norm_vec_le_vecNorm _
    exact hcomp.trans ((div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp ht)
  have hgeom (x z : Vec d) : euclideanDist x z ≤ (d : ℝ) * dist x z := by
    rw [dist_eq_norm, euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  let M := H * (d : ℝ) ^ (1 / 2 : ℝ)
  have hhalf {x z : Vec d} (hx : x ∈ Q) (hz : z ∈ Q) :
      dist (g x) (g z) ≤ M * dist x z ^ (1 / 2 : ℝ) := by
    refine (hdist hx hz).trans ?_
    dsimp only [M]
    rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) dist_nonneg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (euclideanDist_nonneg _ _) (hgeom x z) (by norm_num)) ENNReal.toReal_nonneg
  have hcont : ContinuousOn g Q := by
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hc : Continuous (fun z : Vec d => M * dist z x ^ (1 / 2 : ℝ)) :=
      continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (by intro; right; norm_num))
    have ht := hc.continuousAt.continuousWithinAt (s := Q) (x := x).tendsto
    simp only [dist_self, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    have hmem : ∀ᶠ z in 𝓝[Q] x, z ∈ Q := self_mem_nhdsWithin
    exact hmem.mono fun z hz => hhalf hz hx
  refine MemLp.of_bound (hcont.aestronglyMeasurable hQ.isOpen.measurableSet)
    (M * ((3 : ℝ) ^ j / 2) ^ (1 / 2 : ℝ) + ‖g y‖) ?_
  filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
  have hxy : dist x y ≤ (3 : ℝ) ^ j / 2 := by
    change x ∈ openCube y (3 ^ j) at hx
    rw [openCube_eq_supBall _ (by positivity)] at hx
    exact (Metric.mem_ball.mp hx).le
  have h := hhalf hx hy
  rw [dist_eq_norm] at h
  exact (norm_le_norm_sub_add (g x) (g y)).trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hxy (by norm_num)) (by dsimp [M, H]; positivity))) le_rfl)

private noncomputable def depthSignedExtension {Q : Set (Vec d)}
    (κ : C(closure Q, Mat d)) (sign : Bool) (x : Vec d) : Mat d := by
  classical
  exact if hx : x ∈ Q then
    if sign then κ ⟨x, subset_closure hx⟩ else -κ ⟨x, subset_closure hx⟩
  else 0

private theorem depth_extension_continuousOn {Q : Set (Vec d)}
    (κ : C(closure Q, Mat d)) (sign : Bool) :
    ContinuousOn (depthSignedExtension κ sign) Q := by
  let S : C(closure Q, Mat d) := if sign then κ else -κ
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have he : Q.domRestrict (depthSignedExtension κ sign) =
      S ∘ Set.inclusion (subset_closure : Q ⊆ closure Q) := by
    funext x
    cases sign <;> simp [Set.domRestrict, depthSignedExtension, x.2, S]
  rw [he]
  exact S.continuous.comp (continuous_inclusion subset_closure)

private theorem depth_extension_skew {Q : Set (Vec d)} {κ : C(closure Q, Mat d)}
    (hκ : ∀ x, matTranspose (κ x) = -κ x) (sign : Bool) {x : Vec d} (hx : x ∈ Q) :
    matTranspose (depthSignedExtension κ sign x) = -depthSignedExtension κ sign x := by
  have h : (κ ⟨x, subset_closure hx⟩).transpose = -κ ⟨x, subset_closure hx⟩ := hκ _
  cases sign <;> simp [depthSignedExtension, hx, matTranspose, h]

private theorem depth_extension_tendsto {Q : Set (Vec d)} [CompactSpace (closure Q)]
    {κ : C(closure Q, Mat d)} {κs : ℕ → C(closure Q, Mat d)}
    (hκs : Tendsto κs atTop (𝓝 κ)) (sign : Bool) (hQ : MeasurableSet Q) :
    Tendsto (fun n => eLpNormEssSup (fun x => HilbertVec.applyMat
      (depthSignedExtension (κs n) sign x - depthSignedExtension κ sign x))
      (volume.restrict Q)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases he : ε = ∞
    · exact ⟨1, zero_lt_one, he ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' he, (ENNReal.ofReal_toReal he).le⟩
  obtain ⟨r, hr, hdist⟩ := Metric.uniformContinuous_iff.mp
    (holdercut_applyMat_uniformContinuous (d := d)) δ hδ
  let : PseudoMetricSpace C(closure Q, Mat d) := ContinuousMap.instPseudoMetricSpace _ _
  have ht : ∀ᶠ n in atTop, dist (κs n) κ < r := (Metric.tendsto_nhds.mp hκs) r hr
  filter_upwards [ht] with n hn
  refine (eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem hQ).mono fun x hx => ?_)).trans hδε
  rw [holdercut_applyMat_sub, ← dist_eq_norm]
  apply (hdist ?_).le
  have hd : dist (κs n ⟨x, subset_closure hx⟩) (κ ⟨x, subset_closure hx⟩) < r :=
    (ContinuousMap.dist_apply_le_dist (f := κs n) (g := κ) ⟨x, subset_closure hx⟩).trans_lt hn
  cases sign <;> simpa [depthSignedExtension, hx] using hd

private theorem depth_localTests_limit {j : ℤ} {y : Vec d}
    {nu s alpha Creg : ℝ} (hα : 0 < alpha) {N : ℕ} (hN : 0 < N)
    {u : H1Function (openCube y (3 ^ j))} {f : ℕ → H1Function (openCube y (3 ^ j))}
    (hval : Tendsto (fun n => (f n).toScalarL2) atTop (𝓝 u.toScalarL2))
    (hgrad : Tendsto (fun n => (f n).gradToHilbertVectorL2) atTop (𝓝 u.gradToHilbertVectorL2))
    {g : Vec d → Vec d}
    (htest : ∀ n, LocalDepthHolder j y s alpha Creg N (f n) g ∧
      LocalDepthEnergy j y nu s alpha Creg N (f n) g) :
    LocalDepthHolder j y s alpha Creg N u g ∧ LocalDepthEnergy j y nu s alpha Creg N u g := by
  let V := openCube y (3 ^ (j - 1))
  let Q := openCube y (3 ^ j)
  have hVQ : V ⊆ Q := by
    intro x hx
    exact depth_innerCube_subset hx (le_refl (j - 1)) (by
      rw [openCube_eq_supBall _ (by positivity)]
      exact Metric.mem_ball_self (by positivity))
  have hV : V ∩ Q = V := inter_eq_left.mpr hVQ
  constructor
  · obtain ⟨v, hvae, _, hv⟩ := holdercut_limit (V := V) (Or.inl rfl) hval
      (s := s) (C := Creg * (3 : ℝ) ^ ((1 - alpha) * (N : ℝ))) (K := 1) hα 0 g fun i => by
        rw [show V ∩ openCube y (3 ^ j) = V from hV]
        simpa only [LocalDepthHolder, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
          using (htest i).1
    rw [hV] at hvae
    refine ⟨v, hvae, ?_⟩
    simpa only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] using hv
  · intro x hx n hn
    have hW := depth_innerCube_subset hx (n := n) (by omega)
    have hmain := (tendsto_cutoff_normalized_gradient (subset_rfl : Q ⊆ Q) hgrad).const_mul
      (Real.sqrt nu)
    have hright := (hmain.add_const ((Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2) *
      (holdercutDataSeminorm Q g).toReal)).const_mul
        (Creg * (3 : ℝ) ^ ((1 - alpha) * ((j : ℝ) - n)))
    exact le_of_tendsto_of_tendsto ((tendsto_cutoff_normalized_gradient hW hgrad).const_mul
      (Real.sqrt nu)) hright (Eventually.of_forall fun i => (htest i).2 x hx n hn)

/-- On the skew coefficient carrier, uniform limits preserve admissibility. -/
theorem isClosed_localDepthAdmissible [NeZero d] (j : ℤ) (y : Vec d) {nu s alpha Creg : ℝ}
    (hnu : 0 < nu) (hα : 0 < alpha) (N : ℕ) (hN : 0 < N) :
    let Q := openCube y (3 ^ j)
    letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
    IsClosed {κ : C(closure Q, Mat d) | (∀ x, matTranspose (κ x) = -κ x) ∧
      LocalDepthAdmissible j y nu s alpha Creg κ N} := by
  classical
  intro Q
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
  apply IsSeqClosed.isClosed
  intro κs κ hκs hlim
  have hκskew : ∀ x, matTranspose (κ x) = -κ x := by
    intro x
    ext i k
    have ht (i k : Fin d) : Tendsto (fun n => κs n x i k) atTop (𝓝 (κ x i k)) := by
      have hentry : Continuous (fun A : Mat d => A i k) :=
        (continuous_apply k).comp (continuous_apply i)
      exact ((hentry.comp (continuous_eval_const x)).tendsto κ).comp hlim
    have he (n : ℕ) : κs n x k i = -κs n x i k :=
      congrArg (fun M : Mat d => M i k) ((hκs n).1 x)
    change κ x k i = -κ x i k
    exact tendsto_nhds_unique (ht k i) (by simpa only [he] using (ht i k).neg)
  refine ⟨hκskew, ?_⟩
  intro sign g hg u hu
  let b (n : ℕ) := depthSignedExtension (κs n) sign
  let bInf := depthSignedExtension κ sign
  have hQ := Trace.trace_openCube_domain y (3 ^ j)
  have hQm := hQ.isOpen.measurableSet
  have hb (K : C(closure Q, Mat d)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Q, ‖HilbertVec.applyMat (depthSignedExtension K sign x)‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_univ (X := closure Q)).exists_bound_of_continuousOn
      (holdercut_applyMat_uniformContinuous.continuous.comp K.continuous).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
    have hbnd := (hM ⟨x, subset_closure hx⟩ (mem_univ _)).trans (le_max_left M 0)
    have hneg (A : Mat d) : ‖HilbertVec.applyMat (-A)‖ = ‖HilbertVec.applyMat A‖ := by
      rw [← zero_sub, holdercut_applyMat_sub, HilbertVec.applyMat_zero, zero_sub, norm_neg]
    cases sign <;> simpa [depthSignedExtension, hx, hneg] using hbnd
  have hEll (K : C(closure Q, Mat d)) (hK : ∀ x, matTranspose (K x) = -K x) :
      ∃ Lam, IsEllipticFieldOn nu Lam Q (fun x => nu • (1 : Mat d) +
        depthSignedExtension K sign x) := by
    obtain ⟨M, _, hM⟩ := hb K
    refine ⟨_, holdercut_elliptic hQm hnu (fun i k => ?_)
      (fun x hx => depth_extension_skew hK sign hx) hM⟩
    have hentry : Continuous (fun A : Mat d => A i k) :=
      (continuous_apply k).comp (continuous_apply i)
    exact (hentry.comp_continuousOn (depth_extension_continuousOn K sign)
      ).measurable_piecewise continuousOn_const hQm
  obtain ⟨LamInf, hEllInf⟩ := hEll κ hκskew
  have hEllSeq n := hEll (κs n) (hκs n).1
  choose Lam hEllSeq using hEllSeq
  have hex n := holdercut_weak_exists_unique (by positivity : 0 < (3 : ℝ) ^ j)
    (hEllSeq n) u (depth_load_memVectorL2 hg)
  choose v htrace hv _ using hex
  choose w hw hgw using htrace
  have hvw (n : ℕ) : v n = u + (w n).toH1Function := by
    exact H1Function.ext (funext (hw n)) (funext (hgw n))
  let e (n : ℕ) := eLpNormEssSup (fun x => HilbertVec.applyMat (b n x - bInf x)) (volume.restrict Q)
  have helim : Tendsto e atTop (𝓝 0) := depth_extension_tendsto hlim sign hQm
  have helim' : Tendsto (fun n => (e n).toReal) atTop (𝓝 0) :=
    ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp helim
  have hgrad0 : Tendsto (fun n => ‖(w n).toH1Function.gradToHilbertVectorL2‖)
      atTop (𝓝 0) := by
    have hR := (helim'.mul_const ‖u.gradToHilbertVectorL2‖).div_const nu
    simp only [zero_mul, zero_div] at hR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [helim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))] with n hn
    obtain ⟨M, _, hM⟩ := hb (κs n)
    have hfin : eLpNormEssSup (fun x => HilbertVec.applyMat (b n x)) (volume.restrict Q) < ∞ :=
      (eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem hQm).mono (hM))).trans_lt ENNReal.ofReal_lt_top
    have he := holdercut_approximation_energy_exact hnu
      ((ae_restrict_mem hQm).mono fun x hx => depth_extension_skew (hκs n).1 sign hx)
      (hEllSeq n) hEllInf hfin (hn.trans ENNReal.one_lt_top) (hv n) hu (hgw n)
    apply (le_div_iff₀ hnu).2
    simpa only [e, sub_self, H1Function.gradToHilbertVectorL2_zero, norm_zero, mul_zero,
      zero_add, mul_comm _ nu] using he
  obtain ⟨D, _, hD⟩ := ZeroTraceSobolev.exists_poincare_constant hQ
  have hval0 : Tendsto (fun n => ‖(w n).toH1Function.toScalarL2‖) atTop (𝓝 0) := by
    have ht := hgrad0.const_mul D
    rw [mul_zero] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    simpa only [ZeroTraceSobolev.toL2_ofH10Function, ZeroTraceSobolev.gradient_ofH10Function]
      using hD (ZeroTraceSobolev.ofH10Function (w n))
  have hval : Tendsto (fun n => (v n).toScalarL2) atTop (𝓝 u.toScalarL2) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hvw, H1Function.toScalarL2_add, add_sub_cancel_left] using hval0
  have hgrad : Tendsto (fun n => (v n).gradToHilbertVectorL2) atTop (𝓝 u.gradToHilbertVectorL2) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hvw, H1Function.gradToHilbertVectorL2_add, add_sub_cancel_left] using hgrad0
  exact depth_localTests_limit hα hN hval hgrad fun n => (hκs n).2 sign g hg (v n) (hv n)

end SpontaneousStochasticity.Depth
