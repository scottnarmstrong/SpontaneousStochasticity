module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # Restriction of affine solutions and their errors to a pairing window -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem cube_open (y : Vec d) (m : ℤ) : IsOpen (cube y m) := by
  rw [cube, Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.isOpen_ball

theorem cube_mono (y : Vec d) {m n : ℤ} (h : m ≤ n) : cube y m ⊆ cube y n := by
  unfold cube
  rw [Classical.openCube_eq_supBall _ (by positivity),
    Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball (by gcongr; norm_num)

theorem window_subset {x y : Vec d} {m k l : ℤ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hy : y ∈ cube x (m+k)) : cube y (m+1) ⊆ cube x (m+k+l+1) := by
  apply Set.Subset.trans (cube_mono y (show m+1 ≤ m+k by omega))
  apply Set.Subset.trans _ (cube_mono x (show m+k+1 ≤ m+k+l+1 by omega))
  intro z hz
  unfold cube at hz hy ⊢
  rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball] at hz hy ⊢
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  linarith only [hz, hy, dist_triangle z y x, show 0 < (3 : ℝ) ^ (m+k) by positivity]

open Algsuperdiff.Section3.Cutoff in
theorem recentered_continuous (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (m h : ℤ) (ω : ShellSequence d) (adj : Bool) {f : Vec d → ℝ} {F : Vec d → Vec d}
    {W : Set (Vec d)} (hf : ContinuousOn f W) (hF : ContinuousOn F W) (y : Vec d) :
    ContinuousOn (recentered hP ν m h ω adj f F y) W := by
  have hc : ContDiff ℝ 2 (increment hP ν m h ω) := by
    unfold increment Blocks.normalizedUpperBlock
    apply ContDiff.const_smul
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    simp only [finiteShellIncrement_apply_entry]
    exact ContDiff.sum fun k _ => contDiff_pi.mp (contDiff_pi.mp ((ω k).contDiff_two) i) j
  apply hF.add
  apply (continuousOn_const.mul (hf.sub continuousOn_const)).smul
  apply Continuous.continuousOn
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ fun i _ =>
    ((contDiff_pi.mp (contDiff_pi.mp hc i) j).continuous_fderiv (by norm_num)).clm_apply
      continuous_const

/-- A gradient represented by a continuous solution with controlled pair norm. -/
def Controlled (a : CoeffField d) (m : ℤ) (β s : ℝ) (W : Set (Vec d))
    (g : Vec d → Vec d) (b : ℝ) : Prop :=
  ∃ (u : H1Function W) (F : Vec d → Vec d), u.grad = g ∧ PairAt a m β s u F ∧
    holderPairNorm m β s W u.toFun F ≤ ENNReal.ofReal b

open Algsuperdiff.Section4.Provider.ExcessDecay

/-- The restricted difference has the prescribed gradient and continuous values.
The auxiliary weak solution need agree with it only almost everywhere. -/
theorem controlled_sub {W U V : Set (Vec d)} (ho : IsOpen W) (hU : W ⊆ U) (hV : W ⊆ V)
    {a : CoeffField d} {m : ℤ} {β ν s b : ℝ} {f : H1Function V} {u : H1Function U}
    {L : Vec d → Vec d} (hf : ContinuousOn f.toFun (closure W))
    (hu : ContinuousOn u.toFun (closure W)) (hL : ContinuousOn L (closure W))
    (he : Solves a U (f.toFun - u.toFun) (f.grad - u.grad) L)
    (hb : localSize m β ν s W (f.toFun - u.toFun) (f.grad - u.grad) L ≤ ENNReal.ofReal b) :
    Controlled a m β s W (f.grad - u.grad) b := by
  obtain ⟨w, _, hw, hw'⟩ := he
  let v := f.restrict ho hV - u.restrict ho hU
  have hv : v.toFun = f.toFun - u.toFun := by dsimp only [v]; rw [H1Function.sub_toFun]; rfl
  have hg : v.grad = f.grad - u.grad := by dsimp only [v]; rw [H1Function.sub_grad]; rfl
  have hnorm : holderPairNorm m β s W v.toFun L ≤ ENNReal.ofReal b :=
    by rw [hv]; apply le_trans _ hb; exact le_add_left le_rfl
  refine ⟨v, L, hg, ⟨by rw [hv]; exact hf.sub hu, hL, hnorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩, hnorm⟩
  intro φ
  rw [← isDivFormWeakSolutionOn_restrict ho hU hw' φ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hU hw] with x hx
  change _ = vecDot (matVecMul (a x) (w.grad x)) _
  rw [hx, hg]

theorem controlled_affine {W U : Set (Vec d)} (ho : IsOpen W) (hU : W ⊆ U)
    {a : CoeffField d} {m : ℤ} {β s b : ℝ} {p : Vec d} {u : H1Function U}
    (hu : isDirichletCellPotential U a p u) (hc : ContinuousOn u.toFun (closure W))
    (hb : holderPairNorm m β s W u.toFun 0 ≤ ENNReal.ofReal b) :
    Controlled a m β s W u.grad b :=
  ⟨u.restrict ho hU, 0, rfl, ⟨hc, continuousOn_const, hb.trans_lt ENNReal.ofReal_lt_top,
    isDivFormWeakSolutionOn_restrict ho hU hu.2⟩, hb⟩

end SpontaneousStochasticity.BlockExpansion.FirstMoment
