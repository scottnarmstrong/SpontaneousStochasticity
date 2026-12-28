module

public import SpontaneousStochasticity.Goodexit.SignedDepth
public import SpontaneousStochasticity.Goodexit.Restart
public import SpontaneousStochasticity.Goodexit.Admissible
public import SpontaneousStochasticity.Goodexit.Scales
public import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Goodexit.GoodSites
import SpontaneousStochasticity.Goodexit.CellPlacement
import SpontaneousStochasticity.Goodexit.CellChain
import SpontaneousStochasticity.Goodexit.TorsionTranslation
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Shell.Actions

/-!
# Exit transforms at a chosen scale

The good sites are evaluated in the sample translated to the center of the
annulus. Torsion covariance transports both of their mean-time estimates
back to the original law, so the path family stays arbitrary.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess MeasureTheory Set
open Algsuperdiff.Section3 Algsuperdiff.Section5.Percolation Algsuperdiff.Section5.Support
open Algsuperdiff.Section5.Trace Algsuperdiff.Process.ContinuousPath
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem exit_translate_signed {g : ℝ} (z : Vec d) (j : OmegaReg d g) (negative : Bool) :
    Gauge.translateOmegaReg z (if negative then Gauge.negateOmegaReg j else j) =
      if negative then Gauge.negateOmegaReg (Gauge.translateOmegaReg z j)
      else Gauge.translateOmegaReg z j := by
  cases negative
  · rfl
  · exact Subtype.ext (Shell.translate_negate z j.1)

private theorem exit_mem_translated_cube {r : ℝ} (hr : 0 < r) (z y x : Vec d) :
    x ∈ openCube (z + y) r ↔ x - z ∈ openCube y r := by
  simp only [Classical.openCube_eq_supBall _ hr, Metric.mem_ball, dist_eq_norm]
  abel_nf

private theorem exit_mem_translated_closed_cube {r : ℝ} (hr : 0 < r) (z y x : Vec d) :
    x ∈ closure (openCube (z + y) r) ↔ x - z ∈ closure (openCube y r) := by
  simp only [Classical.closure_openCube_eq_supClosedBall _ hr, Metric.mem_closedBall, dist_eq_norm]
  abel_nf

variable [NeZero d]

/-- At every scale admitted by the signed depth, the crossing gives the
paper's Laplace transform for a translated cube and every admissible law. -/
theorem exit_admissible_laplace_at_scale (M : ABKModel d) {cstar Creg Cinj ep C : ℝ}
    (hcstar : 0 < cstar) (hCinj : 0 < Cinj) (hep : 0 ≤ ep) (hC : 0 < C)
    (hg : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (z : Vec d) (m : ℤ)
    (k : ℕ) (hk16 : (16 : ℝ) ≤ 3 ^ k) (j : OmegaReg d M.gamma) (negative : Bool)
    (hk : translatedExitDepth M Creg (siteThresholdConst Cinj) ep m z j.1 ≤ (k : ℕ∞))
    (L : Vec d → PathLaw d) (K : SubMarkovKernelSemigroup (Vec d))
    (hL : IsAdmissibleExitFamily M.shellPrefix.dimension hg j M.nu_pos negative L K)
    (q : ℝ≥0∞) (hq : q ≠ ⊤)
    (hOneCube : ∀ (U : Set (Vec d)), IsOpen U → ∀ T : NNReal, 0 < T →
      (∀ y ∈ U, (∫⁻ w, ContinuousPath.exitTime U w ∂(L y).toMeasure) ≤
        ((C.toNNReal * T : NNReal) : ℝ≥0∞)) →
      ∀ x : Vec d, (((C⁻¹).toNNReal * T : NNReal) : ℝ≥0∞) ≤
        (∫⁻ w, ContinuousPath.exitTime U w ∂(L x).toMeasure) →
      ∫⁻ w, discountedStoppingWeight (T : ℝ)⁻¹ (ContinuousPath.exitTime U) w
          ∂(L x).toMeasure ≤ q)
    (hgood : ∀ y : Vec d,
      let n := m - (k : ℤ)
      let j' := Gauge.translateOmegaReg z j
      let j'' := if negative then Gauge.negateOmegaReg j' else j'
      Gauge.cutoffSampleOfOmegaReg hg.1 j'' ∈ qEvent M Creg Cinj n y ep →
        let Q := openCube y ((3 : ℝ) ^ n)
        let T := lengthTimeScale M.nu cstar M.gamma ((3 : ℝ) ^ n)
        let w := cubeExitTorsion M.shellPrefix.dimension hg j'' M.nu_pos y n
        (∀ (x : Vec d) (hx : x ∈ Q), w ⟨x, subset_closure hx⟩ ≤ C * T) ∧
        ∀ (x : Vec d) (hx : x ∈ closure (openCube y ((3 : ℝ) ^ (n - 1)))),
          C⁻¹ * T ≤ w ⟨x, subset_closure (exit_closed_middle_subset y n hx)⟩)
    (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ) ^ (m - 1))) :
    let T := lengthTimeScale M.nu cstar M.gamma ((3 : ℝ) ^ (m - (k : ℤ)))
    ∫⁻ w, discountedStoppingWeight T⁻¹ (ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m))) w
      ∂(L x).toMeasure ≤ q ^ ⌈(3 : ℝ) ^ k / (4 * (5 : ℝ) ^ d)⌉₊ := by
  classical
  intro T
  let n := m - (k : ℤ)
  let e := exitCellPlacement z n
  let jz := Gauge.translateOmegaReg z j
  let js := if negative then Gauge.negateOmegaReg j else j
  let jzs := if negative then Gauge.negateOmegaReg jz else jz
  let ω := Gauge.cutoffSampleOfOmegaReg hg.1 jzs
  let Good (v : Site d) := ω ∈ qEvent M Creg Cinj n (rescaledLatticePoint n v) ep
  have hcross Δ (hΔ : IsPathFrom k Δ) :
      (3 / 4 : ℝ) * 3 ^ k ≤ (Δ.toFinset.filter Good).card := by
    have h := centeredExitDepth_goodSites M hCinj hep m jz hk negative Δ hΔ
    dsimp only at h
    rw [qSiteCount_eq_card_filter] at h
    exact h
  have hT : 0 < T := by
    change 0 < lengthTimeScale M.nu cstar M.gamma ((3 : ℝ) ^ n)
    rw [exit_diffusive_time_eq]
    have hn := M.nu_pos
    have hγ := hg.1
    positivity
  let T' := T.toNNReal
  have hT' : 0 < T' := Real.toNNReal_pos.2 hT
  have hcoe : (T' : ℝ) = T := Real.coe_toNNReal T hT.le
  have hone (v : Site d) (hv : Good v) (a : Vec d) (ha : a ∈ e '' closedPartitionCube 0 v) :
      ∫⁻ w, discountedStoppingWeight T⁻¹
        (ContinuousPath.exitTime (e '' openEnlargedPartitionCube 0 v)) w ∂(L a).toMeasure ≤ q := by
    let y := rescaledLatticePoint n v
    let U := openCube (z + y) ((3 : ℝ) ^ n)
    obtain ⟨hcell, hopen⟩ := exit_placed_cells z n v
    change e '' openEnlargedPartitionCube 0 v = U at hopen
    change a ∈ e '' closedPartitionCube 0 v at ha
    rw [hcell] at ha
    change a ∈ closure (openCube (z + y) ((3 : ℝ) ^ (n - 1))) at ha
    have haU : a ∈ U := exit_closed_middle_subset (z + y) n ha
    have hU := (Resolvent.killed_openCube_domain (z + y) ((3 : ℝ) ^ n)).isOpen
    obtain ⟨hup, hlow⟩ := hgood y hv
    have htorsion (b : Vec d) (hb : b ∈ U) :
        let b' := b - z
        let hb' := (exit_mem_translated_cube (by positivity) z y b).1 hb
        cubeExitTorsion M.shellPrefix.dimension hg js M.nu_pos (z + y) n ⟨b, subset_closure hb⟩ =
          cubeExitTorsion M.shellPrefix.dimension hg jzs M.nu_pos y n ⟨b', subset_closure hb'⟩ := by
      intro b' hb'
      have hbz : z + b' = b := by dsimp only [b']; abel
      have hh := exit_torsion_translate M.shellPrefix.dimension hg js M.nu_pos z y n b'
        (subset_closure hb') (by rw [hbz]; exact subset_closure hb)
      have hs : Gauge.translateOmegaReg z js = jzs := exit_translate_signed z j negative
      rw [hs] at hh
      simpa only [Subtype.mk.injEq, hbz] using hh
    have hup' (b : Vec d) (hb : b ∈ U) :
        ∫⁻ w, ContinuousPath.exitTime U w ∂(L b).toMeasure ≤ ((C.toNNReal * T' : NNReal) : ℝ≥0∞) := by
      obtain ⟨hfinite, hmean⟩ := hL.2 (z + y) n b hb
      apply (ENNReal.toReal_le_toReal hfinite.ne ENNReal.coe_ne_top).1
      rw [hmean, htorsion b hb, ENNReal.coe_toReal, NNReal.coe_mul,
        Real.coe_toNNReal _ hC.le, hcoe]
      exact hup _ ((exit_mem_translated_cube (by positivity) z y b).1 hb)
    have hlow' : (((C⁻¹).toNNReal * T' : NNReal) : ℝ≥0∞) ≤
        ∫⁻ w, ContinuousPath.exitTime U w ∂(L a).toMeasure := by
      obtain ⟨hfinite, hmean⟩ := hL.2 (z + y) n a haU
      apply (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hfinite.ne).1
      rw [hmean, htorsion a haU, ENNReal.coe_toReal, NNReal.coe_mul,
        Real.coe_toNNReal _ (inv_nonneg.2 hC.le), hcoe]
      exact hlow _ ((exit_mem_translated_closed_cube (by positivity) z y a).1 ha)
    rw [hopen, ← hcoe]
    exact hOneCube U hU T' hT' hup' a hlow'
  have hmk : n + (k : ℤ) = m := by dsimp only [n]; omega
  obtain ⟨hinner, houter⟩ := exit_placed_annulus z n k
  rw [hmk] at hinner houter
  change e '' Metric.ball (0 : Vec d) ((3 : ℝ) ^ k / 2) = _ at hinner
  have hx' : ‖e.symm x‖ ≤ (3 : ℝ) ^ k / 2 := by
    rw [← hinner] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [e.symm_apply_apply]
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hv :
      ‖v‖ < (3 : ℝ) ^ k / 2).le
  rw [← houter]
  exact exit_laplace_from_crossing hL.1 e k hk16 Good hcross T⁻¹ (by positivity) q hq hone x hx'

end SpontaneousStochasticity.Goodexit
