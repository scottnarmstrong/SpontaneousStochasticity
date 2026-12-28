module

public import SpontaneousStochasticity.Statements.Defs.PathLaw
public import MarkovProcess.Lifetime.ExitTime
public import SpontaneousStochasticity.Statements.Defs.OpenCube
import SpontaneousStochasticity.Scale.WeakTransport
import Mathlib.Basic.ENNReal.Inv

/-! # Affine changes of space and time on the continuous path carrier -/

public section

namespace SpontaneousStochasticity.Scale

open Homogenization MarkovProcess MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {d : ℕ}

/-- The pullback path evaluates the old path at time `T * t` and applies the
inverse spatial map of the coordinate change `x = z + s • y`. -/
@[expose] noncomputable def affinePullbackPath (z : Vec d) (s : ℝ) (T : ℝ≥0)
    (w : ContinuousPath (Vec d)) : ContinuousPath (Vec d) :=
  (⟨fun x => s⁻¹ • (x - z), by fun_prop⟩ :
    C(Vec d, Vec d)).comp (w.comp ⟨fun t => T * t, continuous_const.mul continuous_id⟩)

theorem continuous_affinePullbackPath (z : Vec d) (s : ℝ) (T : ℝ≥0) :
    Continuous (affinePullbackPath z s T) := by
  unfold affinePullbackPath
  exact (ContinuousMap.continuous_postcomp _).comp (ContinuousMap.continuous_precomp _)

/-- Push forward a Euclidean continuous-path law by the inverse spatial map
and the sped-up clock. -/
@[expose] noncomputable def affinePullbackLaw (z : Vec d) (s : ℝ) (T : ℝ≥0)
    (L : PathLaw d) : PathLaw d :=
  L.map (affinePullbackPath z s T)

/-- The old exit time is the new exit time multiplied by the clock factor.
The identity includes paths that never exit. -/
theorem exitTime_affinePullbackPath (z : Vec d) {s : ℝ} (hs : s ≠ 0) {T : ℝ≥0} (hT : T ≠ 0)
    (Q : Set (Vec d)) (w : ContinuousPath (Vec d)) :
    w.exitTime Q =
      (T : ℝ≥0∞) * (affinePullbackPath z s T w).exitTime
        ((fun x => s⁻¹ • (x - z)) '' Q) := by
  let e := ENNReal.mulLeftOrderIso (T : ℝ≥0∞)
    (ENNReal.isUnit_iff.mpr ⟨by exact_mod_cast hT, ENNReal.coe_ne_top⟩)
  have he (a : ℝ≥0∞) : e a = (T : ℝ≥0∞) * a := rfl
  have hi : Function.Injective (fun x : Vec d => s⁻¹ • (x - z)) :=
    (Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs)).injective.comp
      (Homeomorph.subRight z).injective
  have hmem (x : Vec d) : s⁻¹ • (x - z) ∈ (fun y => s⁻¹ • (y - z)) '' Q ↔ x ∈ Q := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact hi hxy ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  unfold ContinuousPath.exitTime
  have hm (S : Set ℝ≥0∞) : e (sInf S) = sInf (e '' S) := by
    rw [sInf_image, e.map_sInf]
  rw [← he, hm]
  congr 1
  ext a
  constructor
  · rintro ⟨t, rfl, ht⟩
    refine ⟨(↑(T⁻¹ * t) : ℝ≥0∞), ⟨T⁻¹ * t, rfl, ?_⟩, ?_⟩
    · change s⁻¹ • (w (T * (T⁻¹ * t)) - z) ∉ (fun x => s⁻¹ • (x - z)) '' Q
      rwa [← mul_assoc, mul_inv_cancel₀ hT, one_mul, hmem]
    · rw [he, ← ENNReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  · rintro ⟨_, ⟨t, rfl, ht⟩, rfl⟩
    refine ⟨T * t, by rw [he, ENNReal.coe_mul], ?_⟩
    change s⁻¹ • (w (T * t) - z) ∉ (fun x => s⁻¹ • (x - z)) '' Q at ht
    rwa [hmem] at ht

/-- The exit-time change for the same cube and clock as the killed resolvent scaling. -/
theorem exitTime_triadic_pullback (gamma : ℝ) (z : Vec d) (l : ℤ)
    (c : Vec d) (r : ℝ) (w : ContinuousPath (Vec d)) :
    let s : ℝ := (3 : ℝ) ^ l
    let T := Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (l : ℝ)))
    w.exitTime (openCube c r) =
      (T : ℝ≥0∞) * (affinePullbackPath z s T w).exitTime
        (openCube (s⁻¹ • (c - z)) (r / s)) := by
  dsimp only
  let s : ℝ := (3 : ℝ) ^ l
  let Q' := openCube (s⁻¹ • (c - z)) (r / s)
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hT : Real.toNNReal ((3 : ℝ) ^ ((2 - gamma) * (l : ℝ))) ≠ 0 :=
    (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have himage : (fun x : Vec d => s⁻¹ • (x - z)) '' openCube c r = Q' := by
    rw [openCube_eq_affine_image z c r hs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, he⟩ := (mem_translateSet_iff_sub_mem.mp hx : x - z ∈ s • Q')
      change s⁻¹ • (x - z) ∈ Q'
      change s • a = x - z at he
      rwa [← he, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    · intro hy
      refine ⟨s • y + z, mem_translateSet_iff_sub_mem.mpr ?_, ?_⟩
      · rw [add_sub_cancel_right]
        exact ⟨y, hy, rfl⟩
      · change s⁻¹ • (s • y + z - z) = y
        rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [exitTime_affinePullbackPath z hs.ne' hT, himage]

end SpontaneousStochasticity.Scale
