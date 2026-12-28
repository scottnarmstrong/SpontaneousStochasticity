module

public import SpontaneousStochasticity.Cellpair.CubeSine
public import SpontaneousStochasticity.Cellpair.SinePolynomial
public import Mathlib.MeasureTheory.Function.L2Space
public import Homogenization.Geometry.CubeMetric
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Density of the Dirichlet sine modes

The positive product modes have dense span in unnormalized cube L².
Only density is used for the sharp Poisson estimate.

Ported from `IsotropicDrift@d432fc42e448244dbb5143eb474c716d49c50ddc`:
`lean/IsotropicDrift/Foundations/CZ/CubeSineBasis.lean`.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace BoundedContinuousFunction

namespace SpontaneousStochasticity.Cellpair

open Homogenization

noncomputable section

variable {d : ℕ}

/-- Positive frequency indices for the product sine basis. -/
abbrev CellpairSineIndex (d : ℕ) := {k : Fin d → ℕ // ∀ i, 0 < k i}

private theorem cellpair_scale_pos (Q : Homogenization.TriadicCube d) : 0 < cubeScaleFactor Q := by
  rw [cubeScaleFactor_eq_two_mul_cubeRadius]
  positivity [cubeRadius_pos Q]

private def angle (z : Vec d) (R : ℝ) (x : Vec d) (i : Fin d) : ℝ :=
  Real.pi / R * (x i - (z i - R / 2))

private theorem angle_mem (Q : Homogenization.TriadicCube d)
    {x : Vec d} (hx : x ∈ openCubeSet Q) (i : Fin d) : angle (cubeCenter Q) (cubeScaleFactor Q) x i ∈ Ioo 0 Real.pi := by
  have hi0 := (openCubeSet_eq_pi_Ioo Q ▸ hx) i (mem_univ i)
  have hi : cubeCenter Q i - cubeRadius Q < x i ∧ x i < cubeCenter Q i + cubeRadius Q := by
    constructor <;> dsimp [cubeCenter, cubeRadius] at * <;> nlinarith [hi0.1, hi0.2]
  rw [angle, show cubeScaleFactor Q / 2 = cubeRadius Q by rw [cubeScaleFactor_eq_two_mul_cubeRadius]; ring]
  refine ⟨mul_pos (div_pos Real.pi_pos (cellpair_scale_pos Q)) (sub_pos.mpr hi.1), ?_⟩
  calc
    _ < Real.pi / cubeScaleFactor Q * cubeScaleFactor Q := mul_lt_mul_of_pos_left (by linarith [hi.2, cubeScaleFactor_eq_two_mul_cubeRadius Q]) (div_pos Real.pi_pos (cellpair_scale_pos Q))
    _ = Real.pi := div_mul_cancel₀ _ (cellpair_scale_pos Q).ne'

private def clampAngles (Q : Homogenization.TriadicCube d) : C(Vec d, cellpairSineAngleCube d) :=
  ⟨fun x => ⟨fun i => min Real.pi (max 0 (angle (cubeCenter Q) (cubeScaleFactor Q) x i)), fun _ _ =>
      ⟨le_min Real.pi_pos.le (le_max_left _ _), min_le_left _ _⟩⟩,
    (continuous_pi fun i =>
      continuous_const.min (continuous_const.max
        (continuous_const.mul ((continuous_apply i).sub continuous_const)))).subtype_mk _⟩

private theorem clampAngles_apply (Q : Homogenization.TriadicCube d)
    {x : Vec d} (hx : x ∈ openCubeSet Q) (i : Fin d) :
    (clampAngles Q x).val i = angle (cubeCenter Q) (cubeScaleFactor Q) x i := by
  have hi := angle_mem Q hx i
  exact (congrArg (min Real.pi) (max_eq_right hi.1.le)).trans (min_eq_right hi.2.le)

private def fromAngles (Q : Homogenization.TriadicCube d) : C(cellpairSineAngleCube d, Vec d) :=
  ⟨fun x i => cubeCenter Q i - cubeRadius Q + (cubeScaleFactor Q / Real.pi) * x.val i,
    continuous_pi fun i => continuous_const.add
      (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))⟩

private theorem fromAngles_clampAngles (Q : Homogenization.TriadicCube d)
    {x : Vec d} (hx : x ∈ openCubeSet Q) : fromAngles Q (clampAngles Q x) = x := by
  funext i
  change cubeCenter Q i - cubeRadius Q + cubeScaleFactor Q / Real.pi * (clampAngles Q x).val i = _
  rw [clampAngles_apply Q hx i]
  unfold angle
  rw [show cubeScaleFactor Q / 2 = cubeRadius Q by rw [cubeScaleFactor_eq_two_mul_cubeRadius]; ring]
  field_simp [(cellpair_scale_pos Q).ne', Real.pi_ne_zero]
  ring

private def angleToLp (Q : Homogenization.TriadicCube d) : C(cellpairSineAngleCube d, ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict (openCubeSet Q)) :=
  haveI : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top Q).ne
  (BoundedContinuousFunction.toLp 2 (volume.restrict (openCubeSet Q)) ℝ).comp <|
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ (clampAngles Q)).comp <|
      (ContinuousMap.linearIsometryBoundedOfCompact (cellpairSineAngleCube d) ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem coe_angleToLp (Q : Homogenization.TriadicCube d)
    (f : C(cellpairSineAngleCube d, ℝ)) :
    angleToLp Q f =ᵐ[volume.restrict (openCubeSet Q)] fun x => f (clampAngles Q x) := by
  let : IsFiniteMeasure (volume.restrict (openCubeSet Q)) := isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top Q).ne
  exact BoundedContinuousFunction.coeFn_toLp 2 _ ℝ _

/-- The positive Dirichlet modes as elements of ordinary cube L². -/
def cellpairSineLp (Q : Homogenization.TriadicCube d) (k : CellpairSineIndex d) : Lp ℝ 2 (volume.restrict (openCubeSet Q)) :=
  (Real.sqrt (2 / cubeScaleFactor Q) ^ d) • angleToLp Q (cellpairAngleSineMode k.val)

/-- The L² mode has the explicit Lebesgue-normalized sine representative on the cube. -/
theorem cellpairSineLp_ae_eq (Q : Homogenization.TriadicCube d) (k : CellpairSineIndex d) :
    cellpairSineLp Q k =ᵐ[volume.restrict (openCubeSet Q)] cellpairDirichletSine (cubeCenter Q) (cubeScaleFactor Q) k.val := by
  change ((Real.sqrt (2 / cubeScaleFactor Q) ^ d) • angleToLp Q (cellpairAngleSineMode k.val) : Lp ℝ 2 (volume.restrict (openCubeSet Q))) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2 / cubeScaleFactor Q) ^ d) (angleToLp Q (cellpairAngleSineMode k.val)),
    coe_angleToLp Q (cellpairAngleSineMode k.val),
    ae_restrict_mem (measurableSet_openCubeSet Q)] with x h₁ h₂ hx
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, cellpair_dirichlet_sine_apply]
  congr 1
  change (∏ i, Real.sin (k.val i * (clampAngles Q x).val i)) = _
  refine Finset.prod_congr rfl fun i _ => congrArg Real.sin ?_
  rw [clampAngles_apply Q hx i]
  unfold angle cellpairSineFrequency
  ring

private theorem weighted_test_mem_sineClosure (Q : Homogenization.TriadicCube d)
    (g : C(cellpairSineAngleCube d, ℝ)) :
    angleToLp Q (g * cellpairAngleSineMode (fun _ => 1)) ∈
      (Submodule.span ℝ (range (cellpairSineLp Q))).topologicalClosure := by
  let M := Submodule.span ℝ (range (cellpairSineLp Q))
  have hR := cellpair_scale_pos Q
  have hp : Real.sqrt (2 / cubeScaleFactor Q) ^ d ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs : Set.MapsTo (angleToLp Q)
      (↑(Submodule.span ℝ {f | ∃ k : Fin d → ℕ, (∀ i, 0 < k i) ∧ cellpairAngleSineMode k = f}) :
        Set C(cellpairSineAngleCube d, ℝ)) M := by
    intro f hf
    exact (Submodule.span_le.mpr (fun f hf => by
      obtain ⟨k, hk, rfl⟩ := hf
      have hmem : cellpairSineLp Q ⟨k, hk⟩ ∈ M := Submodule.subset_span (mem_range_self _)
      have he : (Real.sqrt (2 / cubeScaleFactor Q) ^ d)⁻¹ • cellpairSineLp Q ⟨k, hk⟩ =
          angleToLp Q (cellpairAngleSineMode k) := by
        change (Real.sqrt (2 / cubeScaleFactor Q) ^ d)⁻¹ • ((Real.sqrt (2 / cubeScaleFactor Q) ^ d) •
          angleToLp Q (cellpairAngleSineMode k)) = _
        rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
      change angleToLp Q (cellpairAngleSineMode k) ∈ M
      rw [← he]
      exact M.smul_mem _ hmem) :
        Submodule.span ℝ _ ≤ M.comap (angleToLp Q).toLinearMap) hf
  exact (hs.closure (angleToLp Q).continuous) (cellpair_mul_lowest_angleSineMode_mem_closure g)

private theorem cellpairSineLp_total (Q : Homogenization.TriadicCube d) :
    (Submodule.span ℝ (range (cellpairSineLp Q)))ᗮ = ⊥ := by
  let μ := volume.restrict (openCubeSet Q)
  let M := Submodule.span ℝ (range (cellpairSineLp Q))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_openCubeSet_lt_top Q).ne
  apply le_antisymm _ bot_le
  intro w hw
  change w ∈ Mᗮ at hw
  have hw' : w ∈ M.topologicalClosureᗮ := by rwa [Submodule.orthogonal_closure]
  let s : Vec d → ℝ := fun x => cellpairAngleSineMode (fun _ => 1) (clampAngles Q x)
  have hs : Continuous s := (cellpairAngleSineMode _).continuous.comp (clampAngles Q).continuous
  have hs₁ : ∀ x, ‖s x‖ ≤ 1 := fun x => by
    change ‖∏ i : Fin d, Real.sin ((1 : ℕ) * (clampAngles Q x).val i)‖ ≤ 1
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin d, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [Real.norm_eq_abs]
        exact Real.abs_sin_le_one _)
      _ = 1 := by simp
  have hm : MemLp (fun x => s x * w x) 2 μ := by
    apply (Lp.memLp w).of_le_mul (c := 1) (hs.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
    filter_upwards with x
    change ‖s x * w x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hs₁ x) (norm_nonneg _)
  let v := hm.toLp _
  have ht (f : Vec d →ᵇ ℝ) : ⟪v, BoundedContinuousFunction.toLp 2 μ ℝ f⟫_ℝ = 0 := by
    let g : C(cellpairSineAngleCube d, ℝ) := ⟨fun y => f (fromAngles Q y),
      f.continuous.comp (fromAngles Q).continuous⟩
    have hz := Submodule.inner_left_of_mem_orthogonal (weighted_test_mem_sineClosure Q g) hw'
    rw [L2.inner_def] at hz ⊢
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [hm.coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f,
      coe_angleToLp Q (g * cellpairAngleSineMode (fun _ => 1)),
      ae_restrict_mem (measurableSet_openCubeSet Q)] with x hv hf hangle hx
    rw [Real.inner_apply, Real.inner_apply, hv, hf, hangle, ContinuousMap.mul_apply]
    have hg : g (clampAngles Q x) = f x := congrArg f (fromAngles_clampAngles Q hx)
    rw [hg]
    change s x * w x * f x = w x * (f x * s x)
    ring
  have hdense := BoundedContinuousFunction.toLp_denseRange (p := 2) ℝ μ ℝ (by norm_num)
  have hzero : ⟪v, v⟫_ℝ = 0 :=
    (Set.MapsTo.closure_left (s := range (BoundedContinuousFunction.toLp 2 μ ℝ))
      (t := {0}) (by rintro _ ⟨f, rfl⟩; exact ht f)
      (innerSL ℝ v).continuous isClosed_singleton (hdense v))
  have he : v = 0 := inner_self_eq_zero.mp hzero
  apply (Submodule.mem_bot ℝ).mpr
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ,
    ae_restrict_mem (measurableSet_openCubeSet Q)] with x hv hz hx
  have hpos : 0 < s x := by
    change 0 < ∏ i : Fin d, Real.sin ((1 : ℕ) * (clampAngles Q x).val i)
    refine Finset.prod_pos fun i _ => ?_
    rw [Nat.cast_one, one_mul, clampAngles_apply Q hx i]
    exact Real.sin_pos_of_pos_of_lt_pi (angle_mem Q hx i).1 (angle_mem Q hx i).2
  change v x = _ at hv
  rw [he, hz] at hv
  exact ((mul_eq_zero.mp hv.symm).resolve_left hpos.ne').trans hz.symm

/-- Finite linear combinations of the positive sine modes are dense in cube L². -/
theorem cellpair_sine_span_topologicalClosure (Q : Homogenization.TriadicCube d) :
    (Submodule.span ℝ (Set.range (cellpairSineLp Q))).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr (cellpairSineLp_total Q)

end

end SpontaneousStochasticity.Cellpair
