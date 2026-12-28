module

public import SpontaneousStochasticity.FractionalCaccioppoli.Interior

/-! # Normalized diagonal fractional Caccioppoli estimates -/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book Homogenization.Book.Ch03

private theorem cacc_diagonal_scalar {L l S B X Y θ T : ℝ}
    (hL : 0 ≤ L) (hl : 0 < l) (hS : 0 < S) (horder : l ≤ L)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hθ : 0 ≤ θ)
    (hupper : L / S ≤ T) (hlower : S / l ≤ T) :
    Real.rpow (L / l) θ * (l * X + B * l⁻¹ * Y ^ 2) / S ≤
      max 1 B * Real.rpow T (2 * θ + 1) * (X + (Y / S) ^ 2) := by
  have hT : 0 < T := (div_pos hS hl).trans_le hlower
  have hratio : L / l ≤ T ^ 2 := by
    calc
      L / l = (L / S) * (S / l) := by field_simp
      _ ≤ T ^ 2 := by
        rw [sq]
        exact mul_le_mul hupper hlower (div_nonneg hS.le hl.le) hT.le
  have hpower : Real.rpow (L / l) θ ≤ Real.rpow T (2 * θ) := by
    have hh := Real.rpow_le_rpow (div_nonneg hL hl.le) hratio hθ
    rwa [← Real.rpow_two, ← Real.rpow_mul hT.le] at hh
  have hinner : (l * X + B * l⁻¹ * Y ^ 2) / S ≤
      max 1 B * T * (X + (Y / S) ^ 2) := by
    have hleft : l / S * X ≤ T * X :=
      mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right horder hS.le).trans hupper) hX
    have hright : B * (S / l) * (Y / S) ^ 2 ≤ max 1 B * T * (Y / S) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right ..) hlower (div_nonneg hS.le hl.le)
          (zero_le_one.trans (le_max_left ..))) (sq_nonneg _)
    have hleft' : T * X ≤ max 1 B * T * X := by
      calc
        T * X = 1 * T * X := by rw [one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left ..) hT.le) hX
    calc
      (l * X + B * l⁻¹ * Y ^ 2) / S = l / S * X + B * (S / l) * (Y / S) ^ 2 := by
        field_simp
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (hleft.trans hleft') hright
  have hinner_nonneg : 0 ≤ (l * X + B * l⁻¹ * Y ^ 2) / S := by positivity
  calc
    _ = Real.rpow (L / l) θ * ((l * X + B * l⁻¹ * Y ^ 2) / S) := by ring
    _ ≤ Real.rpow T (2 * θ) * (max 1 B * T * (X + (Y / S) ^ 2)) :=
      mul_le_mul hpower hinner hinner_nonneg (Real.rpow_nonneg hT.le _)
    _ = _ := by
      rw [show Real.rpow T (2 * θ + 1) = Real.rpow T (2 * θ) * T by
        change T ^ (2 * θ + 1) = T ^ (2 * θ) * T
        rw [Real.rpow_add hT, Real.rpow_one]]
      ring

/-- Normalize the energy and force by the same positive reference diffusivity.
The upper and inverse lower ellipticity can be bounded separately before
using this theorem, including by stronger multiscale indices. -/
theorem fractionalCaccioppoli_diagonal {d : ℕ} [NeZero d]
    (s : ℝ) (hs : 0 < s) (hs2 : s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Q : TriadicCube d} {a : CoeffFamily d} {x : Vec d} {g : Vec d → Vec d}
        (u : ForcedCubeSolution Q a g) {S T : ℝ},
        0 < S →
        Ch02.LambdaS Q s a / S ≤ T →
        S / Ch02.lambdaS Q s a ≤ T →
        openCube x ((3 : ℝ) ^ (Q.scale - 1)) ⊆ openCubeSet Q →
        Legacy.ForceSobolevRegularity Q (2 * s) g →
        localizedCoeffEnergyValue (openCube x ((3 : ℝ) ^ (Q.scale - 2)))
            (a.coeffOn Q) u.toH1 / S ≤
          C * Real.rpow T (2 * ((1 - s) / (1 - 2 * s)) + 1) *
            (Real.rpow 3 (-2 * (Q.scale : ℝ)) *
                normalizedL2SqOnSet (openCubeSet Q)
                  (fun y => u.toH1.toFun y - integralAverage (openCubeSet Q) u.toH1.toFun) +
              (Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (2 * s) g / S) ^ 2) := by
  obtain ⟨C, K, hC, _hK, h⟩ := fractionalCaccioppoli_interior (d := d)
  let A := Real.rpow (C / (1 - s - s)) (2 + 4 * s / (1 - s - s)) *
    Real.rpow s (-(2 * s / (1 - s - s)))
  let B := Real.rpow s (-8) / (1 - 2 * s) * K ^ 2
  have hden : 0 < 1 - s - s := by linarith only [hs2]
  have hden' : 0 < 1 - 2 * s := by linarith only [hs2]
  have hA : 0 < A := mul_pos
    (Real.rpow_pos_of_pos (div_pos hC hden) _) (Real.rpow_pos_of_pos hs _)
  have hB : 0 ≤ B :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg hs.le _) hden'.le) (sq_nonneg _)
  refine ⟨A * max 1 B, mul_pos hA (zero_lt_one.trans_le (le_max_left ..)), ?_⟩
  intro Q a x g u S T hS hu hl hp hg
  let L := Ch02.LambdaS Q s a
  let l := Ch02.lambdaS Q s a
  let X := Real.rpow 3 (-2 * (Q.scale : ℝ)) *
    normalizedL2SqOnSet (openCubeSet Q)
      (fun y => u.toH1.toFun y - integralAverage (openCubeSet Q) u.toH1.toFun)
  let Y := Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (2 * s) g
  let θ := (1 - s) / (1 - 2 * s)
  have hL : 0 ≤ L := (Ch02.LambdaSq_finite_pos Q a hs (by norm_num)).le
  have hlpos : 0 < l := Ch02.lambdaSq_finite_pos Q a hs (by norm_num)
  have horder : l ≤ L := by
    simpa only [one_mul] using
      (le_div_iff₀ hlpos).mp (Ch02.one_le_ThetaRatio_of_pos Q a hs hs)
  have hX : 0 ≤ X := by
    unfold X normalizedL2SqOnSet normalizedSetAverage volumeAverage
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (MeasureTheory.integral_nonneg fun _ => sq_nonneg _))
  have hs1 : s < 1 := hs2.trans (by norm_num)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hs1.le) hden'.le
  have he := h u hs hs1 hs hs2 (by linarith only [hs2]) hp hg
  have hσ : 1 - s - s = 1 - 2 * s := by ring
  have hrewrite :
      caccioppoliWithRHSPrefactor C Q a s s *
          (l * Real.rpow 3 (-2 * (Q.scale : ℝ)) *
                normalizedL2SqOnSet (openCubeSet Q)
                  (fun y => u.toH1.toFun y - integralAverage (openCubeSet Q) u.toH1.toFun) +
              (Real.rpow s (-8 : ℝ) / (1 - 2 * s)) * l⁻¹ * (K * Y) ^ 2) =
        A * (Real.rpow (L / l) θ * (l * X + B * l⁻¹ * Y ^ 2)) := by
    unfold caccioppoliWithRHSPrefactor Ch02.ThetaRatio
    dsimp only [A, B, L, l, X, θ]
    rw [hσ]
    ring
  rw [hrewrite] at he
  calc
    _ ≤ (A * (Real.rpow (L / l) θ * (l * X + B * l⁻¹ * Y ^ 2))) / S :=
      div_le_div_of_nonneg_right he hS.le
    _ = A * (Real.rpow (L / l) θ * (l * X + B * l⁻¹ * Y ^ 2) / S) := by ring
    _ ≤ A * (max 1 B * Real.rpow T (2 * θ + 1) * (X + (Y / S) ^ 2)) :=
      mul_le_mul_of_nonneg_left (cacc_diagonal_scalar hL hlpos hS horder hB hX hθ hu hl) hA.le
    _ = _ := by
      change _ = A * max 1 B * Real.rpow T (2 * θ + 1) * (X + (Y / S) ^ 2)
      ring

end SpontaneousStochasticity.FractionalCaccioppoli
