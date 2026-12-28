module

public import SpontaneousStochasticity.Goodexit.SignedDepth

/-!
# Good sites along signed lattice crossings

Passing every levelwise bad-site test implies the ABK local good-cube event.
The signed depth therefore controls the number of good sites for either sign
on each rescaled lattice path, pointwise on the regular event.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section5.Percolation Algsuperdiff.Section5.Support
open Homogenization Set

variable {d : ℕ}

/-- The B-bad site tests dominate failure of the good-cube event for the
geometrically summed threshold in Step 2. -/
theorem exit_goodCube_compl_subset_badSet (M : ABKModel d)
    {Creg Cinj ep : ℝ} (hCinj : 0 < Cinj) (hep : 0 ≤ ep) (n : ℤ) (y : Site d) :
    (qEvent M Creg Cinj n (rescaledLatticePoint n y) ep)ᶜ ⊆
      badSet (siteBadEventFive M Creg (siteThresholdConst Cinj) ep n) y :=
  compl_qEvent_subset_iUnion_siteBadEventFive M n y (siteThresholdConst_pos hCinj).le hep
    (siteThresholdConst_mul_geometric Cinj).le

private theorem cutoffExitDepth_qSiteCount (M : ABKModel d) {Creg Cinj ep : ℝ}
    (hCinj : 0 < Cinj) (hep : 0 ≤ ep) (m : ℤ)
    (ω : CutoffSample d) {k : ℕ}
    (hk : cutoffExitDepth M Creg (siteThresholdConst Cinj) ep m ω ≤ (k : ℕ∞))
    (Γ : List (Site d)) (hΓ : IsPathFrom k Γ) :
    (3 / 4 : ℝ) * 3 ^ k ≤
      (qSiteCount M Creg Cinj (m - (k : ℤ)) ep Γ.toFinset ω : ℝ) := by
  classical
  refine (cutoffExitDepth_crossing M Creg (siteThresholdConst Cinj) ep m ω hk Γ hΓ).trans ?_
  rw [goodVertexCount, qSiteCount_eq_sum_indicator]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ω ∈ (badSet (siteBadEventFive M Creg (siteThresholdConst Cinj) ep
    (m - (k : ℤ))) y)ᶜ
  · have hq : ω ∈ qEvent M Creg Cinj (m - (k : ℤ))
        (rescaledLatticePoint (m - (k : ℤ)) y) ep := by
      by_contra hn
      exact h (exit_goodCube_compl_subset_badSet M hCinj hep _ y hn)
    rw [indicator_of_mem h, indicator_of_mem hq]
  · rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

/-- On the regular event, every crossing at or below the signed depth
has the prescribed number of distinct good sites for either sign. Here the
integer lattice is in units of the side length of the cells. -/
theorem centeredExitDepth_goodSites (M : ABKModel d) {Creg Cinj ep : ℝ}
    (hCinj : 0 < Cinj) (hep : 0 ≤ ep) (m : ℤ)
    (j : OmegaReg d M.gamma) {k : ℕ}
    (hk : centeredExitDepth M Creg (siteThresholdConst Cinj) ep m j.1 ≤ (k : ℕ∞))
    (negative : Bool) (Γ : List (Site d)) (hΓ : IsPathFrom k Γ) :
    let j' := if negative then Gauge.negateOmegaReg j else j
    let ω := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos j'
    (3 / 4 : ℝ) * 3 ^ k ≤
      (qSiteCount M Creg Cinj (m - (k : ℤ)) ep Γ.toFinset ω : ℝ) := by
  let ω := Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos j
  rw [centeredExitDepth_on_regular] at hk
  cases negative
  · exact cutoffExitDepth_qSiteCount M hCinj hep m ω ((le_max_left _ _).trans hk) Γ hΓ
  · have he : Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos (Gauge.negateOmegaReg j) =
        negateCutoffSample ω := Subtype.ext rfl
    change (3 / 4 : ℝ) * 3 ^ k ≤ (qSiteCount M Creg Cinj (m - (k : ℤ)) ep Γ.toFinset
      (Gauge.cutoffSampleOfOmegaReg M.shellPrefix.gamma_pos (Gauge.negateOmegaReg j)) : ℝ)
    rw [he]
    exact cutoffExitDepth_qSiteCount M hCinj hep m (negateCutoffSample ω)
      ((le_max_right _ _).trans hk) Γ hΓ

end SpontaneousStochasticity.Goodexit
