module

public import Algsuperdiff.Section5.Support.SiteFamilyFive
public import Algsuperdiff.Section5.Percolation.Hypotheses
public import SpontaneousStochasticity.Goodexit.Depth
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Measurable crossing tests at a fixed sign

The bad-path event uses the complement of the union of the levelwise bad
site tests, as in ABK (5.19). The good-cube event is implied by passing all
site tests under the geometric threshold condition.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Algsuperdiff.Section3 Algsuperdiff.Section5.Percolation Algsuperdiff.Section5.Support
open MeasureTheory Set

variable {d : ℕ}

private theorem measurable_badPath {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Site d → Set Ω} (hB : ∀ L z, MeasurableSet (B L z))
    (lam : ℝ) (k : ℕ) : MeasurableSet (lightPathEvent B lam k) := by
  classical
  have he : lightPathEvent B lam k =
      ⋃ Γ : List (Site d), ⋃ _ : IsPathFrom k Γ,
        {ω | goodVertexCount B Γ ω < (1 - lam) * 3 ^ k} := by
    ext ω
    simp only [lightPathEvent, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨Γ, hΓ, hs⟩ => ⟨Γ, hΓ, hs⟩, fun ⟨Γ, hΓ, hs⟩ => ⟨Γ, hΓ, hs⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun Γ => MeasurableSet.iUnion fun _ => ?_
  have hcount : Measurable (goodVertexCount B Γ) := by
    unfold goodVertexCount
    exact Finset.measurable_sum _ fun z _ =>
      measurable_const.indicator (MeasurableSet.iUnion fun L => hB L z).compl
  exact measurableSet_lt hcount measurable_const

/-- The percolation depth for a cutoff sample and a fixed sign. It is the
least positive scale separation after which every ABK bad-path test fails
to occur. -/
@[expose] noncomputable def cutoffExitDepth
    (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ) (ω : Cutoff.CutoffSample d) : ℕ∞ :=
  exitFailureDepth (fun k => lightPathEvent
    (siteBadEventFive M Creg C0 ep (m - (k : ℤ))) (1 / 4) k) ω

/-- The one-sign cutoff depth is measurable in the cutoff sample. -/
theorem cutoffExitDepth_measurable (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ) :
    Measurable (cutoffExitDepth M Creg C0 ep m) :=
  exitFailureDepth_measurable fun _ =>
    measurable_badPath (measurableSet_siteBadEventFive M Creg C0 ep _) _ _

/-- At every level at or beyond a finite depth, each crossing has at least
the prescribed number of distinct sites passing all the levelwise tests. -/
theorem cutoffExitDepth_crossing (M : ABKModel d) (Creg C0 ep : ℝ) (m : ℤ)
    (ω : Cutoff.CutoffSample d) {k : ℕ} (hk : cutoffExitDepth M Creg C0 ep m ω ≤ (k : ℕ∞))
    (Γ : List (Site d)) (hΓ : IsPathFrom k Γ) :
    (3 / 4 : ℝ) * 3 ^ k ≤
      goodVertexCount (siteBadEventFive M Creg C0 ep (m - (k : ℤ))) Γ ω := by
  have h := (exitFailureDepth_le_iff _ ω k).1 hk |>.2 k le_rfl
  have h' : (1 - (1 / 4 : ℝ)) * 3 ^ k ≤
      goodVertexCount (siteBadEventFive M Creg C0 ep (m - (k : ℤ))) Γ ω :=
    le_of_not_gt fun hcount => h ⟨Γ, hΓ, hcount⟩
  convert h' using 1
  norm_num

end SpontaneousStochasticity.Goodexit
