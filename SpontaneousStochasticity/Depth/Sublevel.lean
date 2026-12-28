module

public import SpontaneousStochasticity.CutoffRegularity.LocalDepth

/-! # Sublevels of the least local depth -/

public section

namespace SpontaneousStochasticity.Depth

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open CutoffRegularity Holdercut Algsuperdiff.Section4.Support

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem estimateDatum_nonneg (j : ℤ) (y : Vec d) {s : ℝ} (hs : 0 ≤ s)
    (u : Vec d → ℝ) (g : Vec d → Vec d) : 0 ≤ holdercutEstimateDatum j y s u g := by
  unfold holdercutEstimateDatum
  exact add_nonneg (normalizedL2On_nonneg _ _) (mul_nonneg
    (mul_nonneg (inv_nonneg.mpr hs) (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg)

theorem localDepthAdmissible_mono {j : ℤ} {y : Vec d} {nu s alpha Creg : ℝ}
    {κ : C(closure (openCube y (3 ^ j)), Mat d)} {N M : ℕ}
    (hs : 0 ≤ s) (hα : alpha ≤ 1) (hC : 0 ≤ Creg) (hNM : N ≤ M)
    (hN : LocalDepthAdmissible j y nu s alpha Creg κ N) :
    LocalDepthAdmissible j y nu s alpha Creg κ M := by
  intro sign g hg u hu
  obtain ⟨⟨v, hev, hv⟩, henergy⟩ := hN sign g hg u hu
  refine ⟨⟨v, hev, fun x hx z hz => (hv x hx z hz).trans ?_⟩,
    fun x hx n hn => henergy x hx n (by omega)⟩
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNM : (N : ℝ) ≤ M) (sub_nonneg.mpr hα))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
      (estimateDatum_nonneg j y hs u.toFun g))
    (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)

/-- Finite sublevels are the summability event intersected with the admissibility test. -/
theorem localCutoffDepth_le_coe_iff (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (alpha Creg : ℝ) (j m : ℤ) (y : Vec d)
    (ω : ShellSequence d) (N : ℕ) (hα : alpha ≤ 1) (hC : 0 ≤ Creg) :
    let Q := openCube y (3 ^ j)
    letI : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
    localCutoffDepth hP nu alpha Creg j m y ω ≤ (N : ℕ∞) ↔
      Summable (fun l : ℕ => ⨆ x : Q, matrixOperatorNorm (ω (m - (l : ℤ)) x.1)) ∧
        0 < N ∧ LocalDepthAdmissible j y nu (effectiveDiffusivity P hP j nu) alpha Creg
          (CoarseObservables.localCutoff Q m ω) N := by
  classical
  intro Q
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
  let A := fun k : ℕ => 0 < k ∧
    LocalDepthAdmissible j y nu (effectiveDiffusivity P hP j nu) alpha Creg
      (CoarseObservables.localCutoff Q m ω) k
  change _ ↔ _ ∧ A N
  unfold localCutoffDepth
  change (if Summable (fun l : ℕ => ⨆ x : Q, matrixOperatorNorm (ω (m - (l : ℤ)) x.1))
      then if h : ∃ k : ℕ, A k then (Nat.find h : ℕ∞) else ⊤ else ⊤) ≤ (N : ℕ∞) ↔ _
  split_ifs with hs hA
  · rw [Nat.cast_le]
    constructor
    · intro h
      obtain ⟨hpos, hadm⟩ := Nat.find_spec hA
      exact ⟨hs, hpos.trans_le h, localDepthAdmissible_mono
        (effectiveDiffusivity P hP j nu).2.le hα hC h hadm⟩
    · exact fun h => Nat.find_min' hA h.2
  · simp only [top_le_iff, ENat.natCast_ne_top, false_iff]
    exact fun h => hA ⟨N, h.2⟩
  · simp only [top_le_iff, ENat.natCast_ne_top, false_iff]
    exact fun h => hs h.1

end SpontaneousStochasticity.Depth
