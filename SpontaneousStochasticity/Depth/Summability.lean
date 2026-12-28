module

public import SpontaneousStochasticity.CutoffRegularity.LocalDepth
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Local measurability of absolute summability -/

public section

namespace SpontaneousStochasticity.Depth

open Homogenization Homogenization.Book.Ch02 Set MeasureTheory
open Algsuperdiff.Frozen.Assumptions CutoffRegularity
open SpontaneousStochasticity.Classical
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem depth_shellNorm_iSup_dense {Q : Set (Vec d)} [Nonempty Q]
    (hQ : IsCompact (closure Q)) {δ : ℕ → Q} (hδ : DenseRange δ)
    (f : Vec d → ℝ) (hf : Continuous f) :
    (⨆ x : Q, f x.1) = ⨆ n, f (δ n).1 := by
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hf.continuousOn
  have hb : BddAbove (range fun x : Q => f x.1) :=
    ⟨B, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hB _ (subset_closure x.2))⟩
  have hb' : BddAbove (range fun n => f (δ n).1) := hb.mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨δ n, rfl⟩)
  refine le_antisymm (ciSup_le fun x => ?_) (ciSup_le fun n => le_ciSup hb (δ n))
  have hc : IsClosed {z : Q | f z.1 ≤ ⨆ n, f (δ n).1} :=
    isClosed_le (hf.comp continuous_subtype_val) continuous_const
  exact hc.closure_subset_iff.2 (by
    rintro _ ⟨n, rfl⟩
    exact le_ciSup hb' n) (hδ x)

theorem measurableSet_localDepth_summable (j m : ℤ) (y : Vec d) :
    let Q := openCube y (3 ^ j)
    @MeasurableSet (ShellSequence d) (Shell.lowerSigma m Q)
      {ω | Summable (fun l : ℕ => ⨆ x : Q, matrixOperatorNorm (ω (m - (l : ℤ)) x.1))} := by
  let Q := openCube y (3 ^ j)
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m Q
  have hy : y ∈ Q := by
    change y ∈ openCube y (3 ^ j)
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  let : Nonempty Q := ⟨⟨y, hy⟩⟩
  obtain ⟨δ, hδ⟩ := TopologicalSpace.exists_dense_seq Q
  let F (l : ℕ) (ω : ShellSequence d) := ⨆ x : Q, matrixOperatorNorm (ω (m - (l : ℤ)) x.1)
  have hF (l : ℕ) : Measurable (F l) := by
    have he (ω : ShellSequence d) : F l ω = ⨆ n, matrixOperatorNorm (ω (m - (l : ℤ)) (δ n).1) :=
      depth_shellNorm_iSup_dense (localDepth_isCompact_closure j y) hδ _
        (ShellField.continuous_matrixOperatorNorm.comp (ω (m - (l : ℤ))).1.1.continuous)
    rw [funext he]
    apply Measurable.iSup
    intro n
    apply ShellField.continuous_matrixOperatorNorm.measurable.comp
    rw [measurable_iff_comap_le]
    change _ ≤ Shell.lowerSigma m Q
    rw [Shell.lowerSigma, Shell.restrictionSigma_eq_iSup]
    exact le_iSup_of_le (m - (l : ℤ)) (le_iSup_of_le (by omega : m - (l : ℤ) ≤ m)
      (le_iSup_of_le (δ n).1 (le_iSup_of_le (δ n).2 le_rfl)))
  let T (ω : ShellSequence d) := ∑' l, ENNReal.ofReal (F l ω)
  have hT : Measurable T := Measurable.tsum fun l => (hF l).ennreal_ofReal
  change MeasurableSet {ω | Summable fun l => F l ω}
  suffices he : {ω | Summable fun l => F l ω} = T ⁻¹' {⊤}ᶜ by
    rw [he]
    exact hT (measurableSet_singleton _).compl
  ext ω
  change Summable (fun l => F l ω) ↔ T ω ≠ ⊤
  let f (l : ℕ) : ℝ≥0 := ⟨F l ω, Real.iSup_nonneg fun _ => matrixOperatorNorm_nonneg _⟩
  have hf (l : ℕ) : ENNReal.ofReal (F l ω) = (f l : ℝ≥0∞) := by
    change ENNReal.ofReal ((f l : ℝ≥0) : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  have hcoe : (fun l => (f l : ℝ)) = fun l => F l ω := rfl
  change _ ↔ (∑' l, ENNReal.ofReal (F l ω)) ≠ ⊤
  simp only [hf]
  rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, hcoe]

end SpontaneousStochasticity.Depth
