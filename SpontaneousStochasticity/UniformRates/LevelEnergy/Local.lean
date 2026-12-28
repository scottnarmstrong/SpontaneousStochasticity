module

public import SpontaneousStochasticity.UniformRates.LevelEnergy.Flux
public import SpontaneousStochasticity.UniformRates.LevelEnergy.Absorption
import SpontaneousStochasticity.UniformRates.LevelEnergy.Test
import SpontaneousStochasticity.UniformRates.LevelEnergy.Cutoff
import SpontaneousStochasticity.UniformRates.LevelEnergy.Integration
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # Local energy of the upper truncation of a zero-trace solution -/

public section

namespace SpontaneousStochasticity.UniformRates.LevelEnergy

open MeasureTheory Homogenization Set Resolvent

variable {d : ℕ} {Q : Set (Vec d)} {A K : ℝ}

/-- The upper-level inequality, expressed using any measurable realization
of the solution on the outer cube and its extended gradient energy. -/
theorem upper_energy (hQ : IsOpenBoundedConvexDomain Q)
    {u : H10Function Q} {F : Vec d → Vec d} (hF : HasFlux u F K A)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (x : Vec d) (R : ℝ)
    {w g : Vec d → ℝ} (hw : Measurable w) (hm : MemLp w 2 (volume.restrict (openCube x R)))
    (hg : ∀ y, 0 ≤ g y) (hz : ∀ y ∉ Q, g y = 0)
    (hrep : ∀ᵐ y ∂volume.restrict Q, w y = u.toH1Function.toFun y ∧
      g y = vecNormSq (u.toH1Function.grad y))
    {t : ℝ} (ht : 0 ≤ t ∨ openCube x R ⊆ Q)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    let E := {y | t < w y}
    (∫ y in openCube x r ∩ E, g y) ≤
      energyConstant K * ((R - r)⁻¹ ^ 2 * (∫ y in openCube x R, (max (w y - t) 0) ^ 2) +
        A ^ 2 * (volume (openCube x R ∩ E)).toReal) := by
  classical
  intro E
  obtain ⟨η, hη, hc, hs, ho, hb, hd⟩ := exists_cutoff x hr hrR
  obtain ⟨v, hv⟩ := exists_test hQ u ht hη hc hs
  have hE : MeasurableSet E := measurableSet_lt measurable_const hw
  have hJ := integrableOn_vecDot_of_memVectorL2 hF.mem v.toH1Function.grad_memVectorL2
  apply integrate hQ.isOpen.measurableSet (killed_openCube_domain x R)
    (killed_openCube_domain x r).isOpen.measurableSet hE hm (energyConstant_pos K).le
    hg hz hJ (hF.test v)
  filter_upwards [hrep, hv, hF.bounds] with y hy hyv hyF
  rw [hyv, ← hy.1]
  by_cases hW : y ∈ openCube x R
  · rw [indicator_of_mem hW]
    by_cases h : t < w y
    · have he : y ∈ E := h
      rw [ite_eq_left h, indicator_of_mem (show y ∈ openCube x R ∩ E from ⟨hW, he⟩)]
      refine le_trans ?_ (pointwise (F y) (u.toH1Function.grad y) _
        hK hA (hb y) (le_max_right _ _) (inv_nonneg.mpr (sub_nonneg.mpr hrR.le))
        (hd y) hyF.1 hyF.2)
      by_cases hi : y ∈ openCube x r ∩ E
      · rw [indicator_of_mem hi, hy.2, ho y hi.1, one_pow, one_mul]
      · rw [indicator_of_notMem hi]
        exact mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
    · have he : y ∉ E := h
      rw [ite_eq_right h, indicator_of_notMem (show y ∉ openCube x r ∩ E from fun a => he a.2),
        indicator_of_notMem (show y ∉ openCube x R ∩ E from fun a => he a.2)]
      simp [vecDot_zero_right, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  · have hzero : η y = 0 := image_eq_zero_of_notMem_tsupport (fun a => hW (hs a))
    have hi : y ∉ openCube x r ∩ E := fun a => zero_ne_one (hzero.symm.trans (ho y a.1))
    have he : y ∉ openCube x R ∩ E := fun a => hW a.1
    rw [indicator_of_notMem hi, indicator_of_notMem hW, indicator_of_notMem he]
    simp [hzero, vecDot_zero_right]

end SpontaneousStochasticity.UniformRates.LevelEnergy
