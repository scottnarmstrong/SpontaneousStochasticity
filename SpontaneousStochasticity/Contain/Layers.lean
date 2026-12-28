module

public import SpontaneousStochasticity.Contain.CutoffEnergy
public import SpontaneousStochasticity.Contain.CubeCutoff
import SpontaneousStochasticity.Contain.LayerIteration
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Trace.Density
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.ExponentialWeight

/-! # Exact mass loss in concentric cubical layers -/

public section

namespace SpontaneousStochasticity.Contain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Filter
open DivergenceFormProcess.Form DivergenceFormProcess.Decay
open scoped NNReal Topology ENNReal

variable {d : ℕ}

private theorem containment_cube_subset (z : Vec d) {s t : ℝ} (hst : s ≤ t) :
    openCube z s ⊆ openCube z t := by
  intro x hx
  rw [openCube, Set.mem_pi] at hx ⊢
  intro i hi
  obtain ⟨hl, hu⟩ := hx i hi
  exact ⟨by linarith, by linarith⟩

private theorem containment_layer_cutoff_estimate
    (z : Vec d) {s t r : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    {nu lam A : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    {a : CoeffField d} {u : H1Function (openCube z r)}
    (hu : IsScalarForcedWeakSolution a (openCube z r) (fun x => -(lam * u.toFun x)) u)
    (ha : ∀ x ∈ openCube z r, matrixOperatorNorm (a x) ≤ A)
    (hquad : ∀ x ∈ openCube z r, ∀ p,
      vecDot (matVecMul (a x) p) p = nu * vecNormSq p)
    {K : ℝ≥0} (hK : 1 < (K : ℝ) * ((t - s) / 2)) :
    lam * (∫ x in openCube z s, u.toFun x ^ 2) ≤ A ^ 2 / nu * (K : ℝ) ^ 2 *
      ((∫ x in openCube z t, u.toFun x ^ 2) - ∫ x in openCube z s, u.toFun x ^ 2) := by
  let U := openCube z r
  let S := openCube z s
  let T := openCube z t
  let μ := volume.restrict U
  have hU := Trace.trace_openCube_domain z r
  have hS : IsOpen S := (Trace.trace_openCube_domain z s).isOpen
  have hT : IsOpen T := (Trace.trace_openCube_domain z t).isOpen
  have hST : S ⊆ T := containment_cube_subset z hst
  have hTU : T ⊆ U := containment_cube_subset z htr
  have hSU := hST.trans hTU
  obtain ⟨η, hη, hηC, hηT, hηS, hηK⟩ := containment_exists_sharp_cube_cutoff z hs hK
  have htest := containment_cutoff_mass_le hU hnu hu ha hquad hη hηC (hηT.trans hTU)
  have hu2 : Integrable (fun x => u.toFun x ^ 2) μ := u.memL2.integrable_sq
  have hmass : Integrable (fun x => η x ^ 2 * u.toFun x ^ 2) μ := by
    have ⟨hsm, hcmp⟩ := sq_weight_smooth hη hηC
    simpa only [mul_comm] using integrable_sq_mul_memLpTop (u := u)
      ((hsm.continuous.memLp_of_hasCompactSupport hcmp).restrict U)
  have hL : (∫ x in S, u.toFun x ^ 2) ≤ ∫ x, η x ^ 2 * u.toFun x ^ 2 ∂μ := by
    rw [← Measure.restrict_restrict_of_subset hSU, ← integral_indicator hS.measurableSet]
    apply integral_mono (hu2.indicator hS.measurableSet) hmass
    intro x
    by_cases hx : x ∈ S
    · dsimp only
      rw [Set.indicator_of_mem hx, hηS x hx, one_pow, one_mul]
    · rw [Set.indicator_of_notMem hx]
      positivity
  let D (x : Vec d) := vecNormSq (fun i => (fderiv ℝ η x) (basisVec i))
  have hD0 (x : Vec d) (hx : x ∉ T \ S) : D x = 0 := by
    have hderiv : fderiv ℝ η x = 0 := by
      by_cases hxT : x ∈ T
      · have hxS : x ∈ S := by
          by_contra hn
          exact hx ⟨hxT, hn⟩
        have heq : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ S from hS.mem_nhds hxS)
            fun y hy => hηS y hy
        rw [heq.fderiv_eq]
        simp only [fderiv_fun_const, Pi.zero_apply]
      · exact fderiv_of_notMem_tsupport ℝ fun h => hxT (hηT h)
    simp only [D, hderiv, zero_apply, vecNormSq, vecDot, mul_zero, Finset.sum_const_zero]
  have hR : (∫ x, u.toFun x ^ 2 * D x ∂μ) ≤
      (K : ℝ) ^ 2 * ((∫ x in T, u.toFun x ^ 2) - ∫ x in S, u.toFun x ^ 2) := by
    have hTS : MeasurableSet (T \ S) := hT.measurableSet.diff hS.measurableSet
    rw [← setIntegral_sdiff (μ := volume) hS.measurableSet
      (show IntegrableOn (fun x => u.toFun x ^ 2) T from hu2.mono_measure
        (Measure.restrict_mono hTU le_rfl)) hST,
      ← Measure.restrict_restrict_of_subset ((sdiff_subset : T \ S ⊆ T).trans hTU),
      ← integral_indicator hTS, ← integral_const_mul]
    apply integral_mono
    · exact integrable_sq_mul_memLpTop
        (((continuous_gradSq hη).memLp_of_hasCompactSupport (hasCompactSupport_gradSq hηC)).restrict U)
    · exact (hu2.indicator hTS).const_mul _
    · intro x
      dsimp only
      by_cases hx : x ∈ T \ S
      · rw [indicator_of_mem hx, mul_comm ((K : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_left (hηK x) (sq_nonneg _)
      · rw [indicator_of_notMem hx, hD0 x hx, mul_zero, mul_zero]
  rw [mul_assoc]
  exact ((mul_le_mul_of_nonneg_left hL hlam).trans htest).trans
    (mul_le_mul_of_nonneg_left hR (div_nonneg (sq_nonneg A) hnu.le))

/-- The factor (1/5) for the source side increment (2h), with
(h=2A/sqrt{
ulambda}). -/
theorem containment_cube_layer_loss (z : Vec d) {s r nu lam A : ℝ}
    (hs : 0 < s) (hnu : 0 < nu) (hlam : 0 < lam) (hA : 0 < A)
    {a : CoeffField d} {u : H1Function (openCube z r)}
    (hu : IsScalarForcedWeakSolution a (openCube z r) (fun x => -(lam * u.toFun x)) u)
    (ha : ∀ x ∈ openCube z r, matrixOperatorNorm (a x) ≤ A)
    (hquad : ∀ x ∈ openCube z r, ∀ p,
      vecDot (matVecMul (a x) p) p = nu * vecNormSq p) :
    let h := 2 * A / Real.sqrt (nu * lam)
    s + 2 * h ≤ r →
    (∫ x in openCube z s, u.toFun x ^ 2) ≤
      (∫ x in openCube z (s + 2 * h), u.toFun x ^ 2) / 5 := by
  intro h hsr
  let t := s + 2 * h
  let E (v : ℝ) := ∫ x in openCube z v, u.toFun x ^ 2
  have hroot : 0 < Real.sqrt (nu * lam) := Real.sqrt_pos.2 (mul_pos hnu hlam)
  have hh : 0 < h := by dsimp only [h]; positivity
  have hst : s ≤ t := by dsimp only [t]; linarith
  have hgap : (t - s) / 2 = h := by dsimp only [t]; ring
  have hc : Continuous (fun K : ℝ => A ^ 2 / nu * K ^ 2 * (E t - E s)) :=
    (continuous_const.mul (continuous_id.pow 2)).mul continuous_const
  have hb : lam * E s ≤ A ^ 2 / nu * h⁻¹ ^ 2 * (E t - E s) := by
    apply ge_of_tendsto (hc.continuousAt.continuousWithinAt : ContinuousWithinAt _ (Ioi h⁻¹) _)
    filter_upwards [eventually_mem_nhdsWithin (a := h⁻¹) (s := Ioi h⁻¹)] with K hK
    change h⁻¹ < K at hK
    have hK0 : 0 ≤ K := (inv_nonneg.mpr hh.le).trans (le_of_lt hK)
    have hK' : 1 < K * ((t - s) / 2) := by
      rw [hgap]
      exact (div_lt_iff₀ hh).1 (show 1 / h < K by simpa only [one_div] using hK)
    exact containment_layer_cutoff_estimate z hs hst hsr hnu hlam.le hu ha hquad
      (K := ⟨K, hK0⟩) hK'
  have heq : A ^ 2 / nu * h⁻¹ ^ 2 = lam / 4 := by
    dsimp only [h]
    rw [inv_div, div_pow, Real.sq_sqrt (mul_pos hnu hlam).le]
    field_simp
    ring
  rw [heq] at hb
  change E s ≤ E t / 5
  apply (mul_le_mul_iff_right₀ hlam).1
  nlinarith only [hb]

end SpontaneousStochasticity.Contain
