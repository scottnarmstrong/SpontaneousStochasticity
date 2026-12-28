module

public import SpontaneousStochasticity.Grad.LocalPotentials
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Ergodic.Triadic
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Tiling.CubeCoordinates
import Homogenization.Sobolev.Foundations.CubeCoerciveH1
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Gluing stationary potentials

Subtract the mean of the difference on each overlap before passing to the
next cube. The resulting local functions agree almost everywhere on all
nested overlaps and give one spatial (H^1_{mathrm{loc}}) potential.
-/

public section

namespace SpontaneousStochasticity.Grad

open Filter Homogenization MeasureTheory
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private abbrev cube (d n : ℕ) := openCubeSet (originCube d (n : ℤ))

private theorem cube_eq_openCube (n : ℕ) :
    cube d n = openCube (0 : Vec d) ((3 : ℝ) ^ n) := by
  change openCubeSet (originCube d (n : ℤ)) = _
  rw [Ergodic.triadic_openCubeSet_eq_openCube, cubeScaleFactor_originCube, zpow_natCast]
  congr 1
  funext i
  simp [triadicCubeShift, originCube]

private theorem cube_mono {n m : ℕ} (h : n ≤ m) : cube d n ⊆ cube d m := by
  rw [cube_eq_openCube n, cube_eq_openCube m, Classical.openCube_eq_supBall _ (by positivity),
    Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by norm_num))

private theorem exists_mem_cube (x : Vec d) : ∃ n : ℕ, x ∈ cube d n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖x‖) (by norm_num : (1 : ℝ) < 3)
  refine ⟨n, ?_⟩
  rw [cube_eq_openCube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball,
    dist_zero_right]
  linarith

private theorem ae_eq_average_of_grad_zero {n : ℕ} (w : H1Function (cube d n))
    (hgrad : w.grad =ᵐ[volumeMeasureOn (cube d n)] 0) :
    (w : Vec d → ℝ) =ᵐ[volumeMeasureOn (cube d n)]
      fun _ => integralAverage (cube d n) w := by
  let U := cube d n
  let : IsFiniteMeasure (volumeMeasureOn U) :=
    (isOpenBoundedConvexDomain_openCubeSet (originCube d (n : ℤ))).isFiniteMeasure_restrict_volume
  have hzero : w.gradToVectorL2 = 0 := by
    apply Lp.ext
    exact w.coeFn_gradToVectorL2.trans (hgrad.trans (Lp.coeFn_zero _ _ _).symm)
  have hn := (scaledOriginCubeMeanZeroH1CoerciveEstimate d n).bound_subAverage w
  rw [hzero, norm_zero, mul_zero, H1MeanZeroFunction.valueL2Norm] at hn
  have he : w.toMeanZero.toScalarL2 = 0 := norm_le_zero_iff.mp hn
  have hsub : (w.subAverage : Vec d → ℝ) =ᵐ[volumeMeasureOn U] 0 := by
    have hu := w.toMeanZero.toH1Function.coeFn_toScalarL2
    rw [H1Function.toMeanZero_toH1Function] at hu
    change (w.toMeanZero.toScalarL2 : Vec d → ℝ) =ᵐ[volumeMeasureOn U] w.subAverage at hu
    rw [he] at hu
    exact hu.symm.trans (Lp.coeFn_zero _ _ _)
  filter_upwards [hsub] with x hx
  change w.subAverage x = 0 at hx
  exact sub_eq_zero.mp (by simpa only [H1Function.subAverage_apply] using hx)

private noncomputable def gluedPieces
    (raw : ∀ n : ℕ, H1Function (cube d n)) (n : ℕ) : H1Function (cube d n) :=
  match n with
  | 0 => raw 0
  | k + 1 =>
    let U := cube d k
    let V := cube d (k + 1)
    let : IsFiniteMeasure (volumeMeasureOn V) :=
      (isOpenBoundedConvexDomain_openCubeSet (originCube d ((k + 1 : ℕ) : ℤ))).isFiniteMeasure_restrict_volume
    let earlier := gluedPieces raw k
    (raw (k + 1)).addConst (-integralAverage U (fun x => raw (k + 1) x - earlier x))

private theorem gluedPieces_grad (raw : ∀ n : ℕ, H1Function (cube d n)) (n : ℕ) (x : Vec d) :
    (gluedPieces raw n).grad x = (raw n).grad x := by
  cases n with
  | zero => rfl
  | succ k => simp only [gluedPieces, H1Function.grad_addConst]

private theorem glue_nested_potentials {G : Vec d → Vec d}
    (raw : ∀ n : ℕ, H1Function (cube d n))
    (hraw : ∀ n, (raw n).grad =ᵐ[volumeMeasureOn (cube d n)] G) :
    ∃ w : Vec d → ℝ, ∀ n : ℕ,
      MemScalarL2 (cube d n) w ∧ GradMemL2On (cube d n) G ∧ HasWeakGradientOn (cube d n) w G := by
  let u := gluedPieces raw
  have hgrad (n : ℕ) : (u n).grad =ᵐ[volumeMeasureOn (cube d n)] G :=
    (hraw n).mono fun x hx => (gluedPieces_grad raw n x).trans hx
  have hstep (n : ℕ) : (u (n + 1) : Vec d → ℝ) =ᵐ[volumeMeasureOn (cube d n)] u n := by
    have hsub := cube_mono (d := d) (Nat.le_succ n)
    let v := (raw (n + 1)).restrict (isOpen_openCubeSet _) hsub + -(u n)
    have hzero : v.grad =ᵐ[volumeMeasureOn (cube d n)] 0 := by
      filter_upwards [(hraw (n + 1)).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
        hgrad n] with x h₁ h₂
      change (raw (n + 1)).grad x + (-1 : ℝ) • (u n).grad x = 0
      rw [h₁, h₂, neg_one_smul, add_neg_cancel]
    filter_upwards [ae_eq_average_of_grad_zero v hzero] with x hx
    change raw (n + 1) x + (-1 : ℝ) * u n x = integralAverage (cube d n) v at hx
    rw [show (u (n + 1)) x = (raw (n + 1)).addConst
      (-integralAverage (cube d n) (fun y => raw (n + 1) y - u n y)) x by
      simp only [u, gluedPieces]]
    have he : (fun y => raw (n + 1) y - u n y) = (v : Vec d → ℝ) := by
      funext y
      change raw (n + 1) y - u n y = raw (n + 1) y + (-1 : ℝ) * u n y
      rw [neg_one_mul, sub_eq_add_neg]
    rw [he]
    rw [H1Function.addConst_apply]
    linarith only [hx]
  have hagree (n m : ℕ) (h : n ≤ m) :
      (u m : Vec d → ℝ) =ᵐ[volumeMeasureOn (cube d n)] u n := by
    induction m, h using Nat.le_induction with
    | base => exact EventuallyEq.rfl
    | succ k hk ih =>
      exact ((hstep k).filter_mono (ae_mono (Measure.restrict_mono (cube_mono hk) le_rfl))).trans ih
  classical
  let w (x : Vec d) := u (Nat.find (exists_mem_cube x)) x
  refine ⟨w, fun n => ?_⟩
  have hval : w =ᵐ[volumeMeasureOn (cube d n)] u n := by
    have hall : ∀ᵐ x ∂volumeMeasureOn (cube d n), ∀ k : ℕ,
        k ≤ n → x ∈ cube d k → u n x = u k x := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hk : k ≤ n
      · exact (ae_restrict_iff' (isOpen_openCubeSet _).measurableSet).1 (hagree k n hk)
          |>.filter_mono (ae_mono Measure.restrict_le_self) |>.mono (fun _ hx _ => hx)
      · exact Eventually.of_forall fun _ h => (hk h).elim
    filter_upwards [hall, ae_restrict_mem (isOpen_openCubeSet _).measurableSet] with x h hx
    exact (h _ (Nat.find_min' (exists_mem_cube x) hx) (Nat.find_spec (exists_mem_cube x))).symm
  refine ⟨(u n).memL2.ae_eq hval.symm, fun i => ?_, fun i ψ hψ hc hs => ?_⟩
  · exact ((u n).gradMemL2 i).ae_eq ((hgrad n).fun_comp fun z => z i)
  · calc
      _ = ∫ x in cube d n, u n x * fderiv ℝ ψ x (basisVec i) :=
        integral_congr_ae (hval.mono fun _ hx => by rw [hx])
      _ = -∫ x in cube d n, (u n).grad x i * ψ x :=
        (u n).hasWeakGradient i ψ hψ hc hs
      _ = _ := congrArg Neg.neg (integral_congr_ae ((hgrad n).mono fun x hx => congrArg (fun z : Vec d => z i * ψ x) hx))

/-- Each stationary potential realization is the weak gradient of one
locally (H^1) potential on the common triadic exhaustion. -/
theorem ae_global_potential_of_mem_shellPotentialSpace (hP : ShellLaw d gamma cstar P)
    {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    {u : Lp (HilbertVec d) 2 P.toMeasure} (hu : u ∈ shellPotentialSpace P m) :
    ∀ᵐ ω ∂P.toMeasure, ∃ w : Vec d → ℝ, ∀ M : ℕ+,
      let G := fun x => (shellRealization u ω x).toVec
      MemScalarL2 (triadicCube d M) w ∧ GradMemL2On (triadicCube d M) G ∧
        HasWeakGradientOn (triadicCube d M) w G := by
  classical
  filter_upwards [ae_local_potential_of_mem_shellPotentialSpace hP hu] with ω hω
  choose raw hraw using fun n : ℕ => hω n
  obtain ⟨w, hw⟩ := glue_nested_potentials raw (fun n =>
    (hraw n).fun_comp HilbertVec.toVec)
  refine ⟨w, fun M => ?_⟩
  rw [← Tiling.tiling_cubeDomain_origin_eq_triadicCube d M, Homogenization.Book.Ch02.cubeDomain_coe]
  exact hw M

end SpontaneousStochasticity.Grad
