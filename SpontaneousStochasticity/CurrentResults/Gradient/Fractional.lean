module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import SpontaneousStochasticity.CurrentResults.Gradient.Projection
import SpontaneousStochasticity.CurrentResults.Gradient.Telescope
import SpontaneousStochasticity.Cellpair.FractionalVectorProjection

/-! # Fractional tests with constants independent of the outer cube -/

public section

namespace SpontaneousStochasticity.CurrentResults.Gradient

open Cellpair Homogenization MeasureTheory Yaglom

variable {d : ℕ}

private theorem side_power (M : ℕ+) (n : ℕ) (θ : ℝ) :
    (cubeScaleFactor (originCube d (M : ℤ)) / (3 : ℝ) ^ (M.val + n)) ^ θ =
      ((3 : ℝ) ^ θ)⁻¹ ^ n := by
  rw [cubeScaleFactor_originCube, zpow_natCast, pow_add,
    ← div_div, div_self (by positivity), one_div, Real.inv_rpow (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ),
    Real.rpow_mul (by norm_num), Real.rpow_natCast, inv_pow]

/-- At every order above half the cost exponent, the gradient pairing is
bounded by the whole-space Sobolev norm of the test with a uniform constant. -/
theorem fractional_pairing [NeZero d] {a θ : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hθ : a / 2 < θ) (hθ' : θ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
      (ν : PosReal) (M : ℕ+) {K : ℝ}, 1 ≤ K → CellControl hg k ν M K a →
      ∀ (v : H1Function (triadicCube d M : Set (Vec d)))
        (j : CurrentWithDivergence (triadicCube d M)) (G : Vec d → Vec d),
        MemLp G 2 volume → ∀ C : Fin d → ℝ,
        (∀ i, HasSobolevNormLE θ (fun x => G x i) (C i)) →
        |∫ x in (triadicCube d M : Set (Vec d)), vecDot (v.grad x) (G x)| ≤
          B * (Real.sqrt K * Real.sqrt (currentEnergy hg k ν v j).toReal + K * ‖j.1.2‖) *
            Real.sqrt (∑ i, C i ^ 2) := by
  obtain ⟨A, hA, ht⟩ :=
    exists_cellpair_fractional_vector_projection_le d (by linarith : 0 < θ) hθ'
  let p := (3 : ℝ) ^ (a / 2)
  let q := ((3 : ℝ) ^ θ)⁻¹
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hpq : p * q < 1 := by
    dsimp only [p, q]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hθ
  let L := 1 + p * (1 - p * q)⁻¹
  have hL : 0 ≤ L := by dsimp only [L]; positivity [sub_pos.mpr hpq]
  refine ⟨L * max 1 (Real.sqrt (d : ℝ)) * A, by positivity, ?_⟩
  intro γ hg k ν M K hK hc v j G hG C hC
  let Q := originCube d (M : ℤ)
  let E := max 1 (Real.sqrt (d : ℝ)) *
    (Real.sqrt K * Real.sqrt (currentEnergy hg k ν v j).toReal + K * ‖j.1.2‖)
  have hE : 0 ≤ E := by positivity [zero_le_one.trans hK]
  have hF : MemVectorL2 (openCubeSet Q) v.grad := by
    rw [← triadicCube_eq_cellpair_openCubeSet]
    exact v.grad_memVectorL2
  obtain ⟨hnorm, hres⟩ := ht Q G hG C hC
  have h := pairing_from_depth Q M.val hF
    (hG.mono_measure Measure.restrict_le_self) hE hp hq hpq
    (fun n => (projection_bound hK ha ha' hc v j n).2) hnorm
    (fun n => by
      have hr := hres (M.val + n)
      rw [side_power] at hr
      exact hr)
  rw [← triadicCube_eq_cellpair_openCubeSet] at h
  exact h.trans_eq (by dsimp only [E, L]; ring)

end SpontaneousStochasticity.CurrentResults.Gradient
