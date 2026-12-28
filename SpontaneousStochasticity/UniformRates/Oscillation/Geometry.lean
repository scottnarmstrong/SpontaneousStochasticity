module

public import SpontaneousStochasticity.UniformRates.Oscillation.Iteration

/-! # Choosing a sign and an admissible interval of levels -/

public section

namespace SpontaneousStochasticity.UniformRates.Oscillation

open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The upper endpoint after reflecting the given interval, if requested. -/
@[expose] def endpoint (sign : Bool) (a b : ℝ) : ℝ := if sign then -a else b

private theorem exterior_cube (x z : Vec d) {r L : ℝ} (hr : 0 < r)
    (h : ¬ openCube x (r/2) ⊆ openCube z L) :
    ∃ c : Vec d, openCube c (r/16) ⊆ openCube x (3*r/4) \ openCube z L := by
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h
  rw [openCube, mem_univ_pi] at hy'
  obtain ⟨i,hi⟩ := not_forall.mp hy'
  have hin (δ : ℝ) (hδ : |δ| ≤ r/32) :
      openCube (fun j => y j + δ) (r/16) ⊆ openCube x (3*r/4) := by
    intro w hw
    refine mem_univ_pi.mpr fun j => ?_
    have hj := mem_univ_pi.mp hy j
    have hj' := mem_univ_pi.mp hw j
    obtain ⟨h₁,h₂⟩ := abs_le.mp hδ
    exact ⟨by linarith [hj.1,hj'.1], by linarith [hj.2,hj'.2]⟩
  rcases not_and_or.mp hi with hl|hu
  · refine ⟨fun j => y j + -(r/32), fun w hw =>
      ⟨hin _ (by rw [abs_neg,abs_of_pos (by positivity)]) hw, fun hz => ?_⟩⟩
    exact hl (by linarith [(mem_univ_pi.mp hw i).2, (mem_univ_pi.mp hz i).1])
  · refine ⟨fun j => y j + r/32, fun w hw =>
      ⟨hin _ (by rw [abs_of_pos (by positivity)]) hw, fun hz => ?_⟩⟩
    exact hu (by linarith [(mem_univ_pi.mp hw i).1, (mem_univ_pi.mp hz i).2])

private theorem interior_sign (hd : 2 ≤ d) (x : Vec d) {w : Vec d → ℝ}
    (hw : Measurable w) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    ∃ sign : Bool, (r/16)^d ≤ (r/4)^d -
      mass x (r/4) (signed sign w) (endpoint sign a b - (b-a)/2) := by
  let E (sign : Bool) := openCube x (r/4) \
    {y | endpoint sign a b - (b-a)/2 < signed sign w y}
  have he (sign) : volume.real (E sign) = (r/4)^d -
      mass x (r/4) (signed sign w) (endpoint sign a b - (b-a)/2) :=
    low_mass x (by positivity) (signed_meas sign hw) _
  have hsub : openCube x (r/4) ⊆ E false ∪ E true := by
    intro y hy
    by_cases h : w y ≤ (a+b)/2
    · refine Or.inl ⟨hy, ?_⟩
      change ¬ b - (b-a)/2 < w y
      linarith
    · refine Or.inr ⟨hy, ?_⟩
      change ¬ -a - (b-a)/2 < -w y
      linarith
  have hfin : volume (E false ∪ E true) ≠ ∞ :=
    measure_ne_top_of_subset (union_subset sdiff_subset sdiff_subset) (cube_fin x (r/4))
  have h := (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)
  rw [cube_vol x (by positivity)] at h
  have h2 := (twice_pow hd (by positivity : 0 ≤ r/16) (by linarith : 2*(r/16) ≤ r/4)).trans h
  by_cases hf : (r/16)^d ≤ volume.real (E false)
  · exact ⟨false,hf.trans_eq (he false)⟩
  · exact ⟨true,(show (r/16)^d ≤ volume.real (E true) by linarith).trans_eq (he true)⟩

/-- On an interior cube one sign has enough mass below its midpoint.
At a face the zero extension supplies this mass for the sign whose
midpoint is nonnegative. -/
theorem choose_sign (hd : 2 ≤ d) (x z : Vec d) {w : Vec d → ℝ} (hw : Measurable w)
    {r L : ℝ} (hr : 0 < r) (a b : ℝ) (hz : ∀ y ∉ openCube z L, w y = 0) :
    ∃ (sign : Bool) (R S : ℝ), r/4 ≤ S ∧ r/16 ≤ R-S ∧ R ≤ r ∧
      (0 ≤ endpoint sign a b - (b-a)/2 ∨ openCube x R ⊆ openCube z L) ∧
      (r/16)^d ≤ S^d - mass x S (signed sign w) (endpoint sign a b - (b-a)/2) := by
  by_cases hi : openCube x (r/2) ⊆ openCube z L
  · obtain ⟨sign,hs⟩ := interior_sign hd x hw hr a b
    exact ⟨sign,r/2,r/4,le_rfl,by linarith,by linarith,Or.inr hi,hs⟩
  obtain ⟨c,hc⟩ := exterior_cube x z hr hi
  obtain ⟨sign,hs⟩ : ∃ sign : Bool, 0 ≤ endpoint sign a b - (b-a)/2 := by
    rcases le_total 0 (a+b) with h|h
    · exact ⟨false,by change 0 ≤ b - (b-a)/2; linarith⟩
    · exact ⟨true,by change 0 ≤ -a - (b-a)/2; linarith⟩
  refine ⟨sign,r,3*r/4,by linarith,by linarith,le_rfl,Or.inl hs,?_⟩
  rw [← low_mass x (by positivity) (signed_meas sign hw), ← cube_vol c (by positivity : 0 < r/16)]
  apply measureReal_mono _ (measure_ne_top_of_subset sdiff_subset (cube_fin x _))
  intro y hy
  obtain ⟨hin,hout⟩ := hc hy
  refine ⟨hin, ?_⟩
  change ¬ endpoint sign a b - (b-a)/2 < signed sign w y
  apply not_lt.mpr
  simpa only [signed, hz y hout, neg_zero, ite_self] using hs

end SpontaneousStochasticity.UniformRates.Oscillation
