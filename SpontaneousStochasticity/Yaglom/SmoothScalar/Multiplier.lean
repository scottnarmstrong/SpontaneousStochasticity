module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Matrix.Normed

/-! # Pointwise multipliers on the real whole-space L² classes -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

noncomputable section

/-- The Euclidean dot product in the project's coordinate convention. -/
theorem smoothScalar_inner_eq_vecDot {d : ℕ} (u v : EVec d) :
    inner ℝ u v = vecDot (WithLp.ofLp u) (WithLp.ofLp v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vecDot, mul_comm]

/-- The operator norm for the Euclidean vector norm is at most (d) times
the largest entry norm. -/
theorem smoothScalar_matVec_norm_le {d : ℕ} (A : Mat d) (v : EVec d) :
    ‖(WithLp.toLp 2 (matVecMul A (WithLp.ofLp v)) : EVec d)‖ ≤ (d : ℝ) * ‖A‖ * ‖v‖ := by
  have hentry (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := Matrix.norm_entry_le_entrywise_sup_norm A
  have hrow (i : Fin d) : ‖(WithLp.toLp 2 (A i) : EVec d)‖ ^ 2 ≤ d * ‖A‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _j : Fin d, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = _ := by simp
  have hcoord (i : Fin d) :
      ‖matVecMul A (WithLp.ofLp v) i‖ ^ 2 ≤ (d * ‖A‖ ^ 2) * ‖v‖ ^ 2 := by
    have hc : ‖matVecMul A (WithLp.ofLp v) i‖ ≤
        ‖(WithLp.toLp 2 (A i) : EVec d)‖ * ‖v‖ := by
      simpa only [smoothScalar_inner_eq_vecDot, vecDot, matVecMul] using
        (norm_inner_le_norm (𝕜 := ℝ) (WithLp.toLp 2 (A i) : EVec d) v)
    calc
      _ ≤ (‖(WithLp.toLp 2 (A i) : EVec d)‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin d, (d * ‖A‖ ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = _ := by simp; ring

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem multiplier_memLp (A : α → E →ₗ[ℝ] F) {C : ℝ}
    (hm : ∀ u : Lp E 2 μ, AEStronglyMeasurable (fun x => A x (u x)) μ)
    (hb : ∀ x z, ‖A x z‖ ≤ C * ‖z‖) (u : Lp E 2 μ) :
    MemLp (fun x => A x (u x)) 2 μ :=
  (Lp.memLp u).of_le_mul (hm u) (.of_forall fun x => hb x (u x))

private theorem multiplier_norm_toLp (A : α → E →ₗ[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ u : Lp E 2 μ, AEStronglyMeasurable (fun x => A x (u x)) μ)
    (hb : ∀ x z, ‖A x z‖ ≤ C * ‖z‖) (u : Lp E 2 μ) :
    ‖(multiplier_memLp A hm hb u).toLp _‖ ≤ C * ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm u) (.of_forall fun x => hb x (u x)) 2)

/-- The continuous linear action of a measurably varying, uniformly bounded
family of linear maps on L². -/
noncomputable def smoothScalar_multiplier (A : α → E →ₗ[ℝ] F) {C : ℝ}
    (hC : 0 ≤ C)
    (hm : ∀ u : Lp E 2 μ, AEStronglyMeasurable (fun x => A x (u x)) μ)
    (hb : ∀ x z, ‖A x z‖ ≤ C * ‖z‖) : Lp E 2 μ →L[ℝ] Lp F 2 μ := by
  let m := multiplier_memLp A hm hb
  let L : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := fun u => (m u).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(m (u + v)).coeFn_toLp, (m u).coeFn_toLp, (m v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((m u).toLp _) ((m v).toLp _)] with x he hu hv huv hs
        simp only [Pi.add_apply, he, hs, hu, hv, huv, map_add]
      map_smul' := by
        intro r u
        apply Lp.ext
        filter_upwards [(m (r • u)).coeFn_toLp, (m u).coeFn_toLp, Lp.coeFn_smul r u,
          Lp.coeFn_smul r ((m u).toLp _)] with x he hu hr hs
        simp only [RingHom.id_apply, Pi.smul_apply, he, hs, hu, hr, map_smul] }
  refine L.mkContinuous C fun u => ?_
  change ‖(m u).toLp _‖ ≤ C * ‖u‖
  exact multiplier_norm_toLp A hC hm hb u

theorem smoothScalar_multiplier_ae (A : α → E →ₗ[ℝ] F) {C : ℝ}
    (hC : 0 ≤ C)
    (hm : ∀ u : Lp E 2 μ, AEStronglyMeasurable (fun x => A x (u x)) μ)
    (hb : ∀ x z, ‖A x z‖ ≤ C * ‖z‖) (u : Lp E 2 μ) :
    (⇑(smoothScalar_multiplier A hC hm hb u)) =ᵐ[μ] fun x => A x (u x) :=
  (multiplier_memLp A hm hb u).coeFn_toLp

theorem smoothScalar_multiplier_bound (A : α → E →ₗ[ℝ] F) {C : ℝ}
    (hC : 0 ≤ C)
    (hm : ∀ u : Lp E 2 μ, AEStronglyMeasurable (fun x => A x (u x)) μ)
    (hb : ∀ x z, ‖A x z‖ ≤ C * ‖z‖) (u : Lp E 2 μ) :
    ‖smoothScalar_multiplier A hC hm hb u‖ ≤ C * ‖u‖ :=
  multiplier_norm_toLp A hC hm hb u

end

end SpontaneousStochasticity.Yaglom
