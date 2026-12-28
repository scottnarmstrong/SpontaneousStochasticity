module

public import SpontaneousStochasticity.Holderlocal.TileEstimate
public import SpontaneousStochasticity.Classical.CampanatoAverages
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding

/-! # Restricting the load and oscillation to a tile's parent -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory
open Algsuperdiff.Section4 Support Provider.Regularity
open SpontaneousStochasticity.Classical
open scoped ENNReal

variable {d : ℕ}

theorem holderlocal_pair_load_pointwise {U : Set (Vec d)} (α : ℝ) (F : Vec d → Vec d)
    (hK : Pairing.pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F) < ⊤)
    (x : Vec d) (hx : x ∈ U) (y : Vec d) (hy : y ∈ U) :
    euclideanDist (F x) (F y) ≤
      (Pairing.pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F)).toReal * euclideanDist x y ^ α := by
  by_cases hxy : x = y
  · subst y
    rw [euclideanDist, sub_self, euclideanNorm_eq_norm_ofVec,
      show HilbertVec.ofVec (0 : Vec d) = 0 from rfl, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have ht : 0 < euclideanDist x y := by
    rw [euclideanDist_eq_norm_sub_ofVec]
    have h := (HilbertVec.continuousLinearEquivVec d).symm.injective
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hxy (h he)))
  have hh : ENNReal.ofReal (euclideanDist (F x) (F y) / euclideanDist x y ^ α) ≤
      Pairing.pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ F) := by
    rw [euclideanDist_eq_norm_sub_ofVec]
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
      (le_iSup_of_le hxy le_rfl))))
  have he := ENNReal.toReal_mono hK.ne hh
  rw [ENNReal.toReal_ofReal (div_nonneg (euclideanDist_nonneg _ _)
    (Real.rpow_nonneg ht.le _))] at he
  exact (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mp he

/-- The Hölder load on the outer cube controls the half-Hölder seminorm on
each scale-`m` parent. -/
theorem holderlocal_half_load_on_parent [NeZero d] {m : ℤ} {z : Vec d}
    (k : HolderTiles d m) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 4) (F : Vec d → Vec d)
    (hF : Pairing.pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ (m + 2))) (1 - β)
       (HilbertVec.ofVec ∘ F) < ⊤) :
    let Q := openCube (holderTileCenter z k) ((3 : ℝ) ^ m)
    let K := Pairing.pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ (m + 2))) (1 - β)
      (HilbertVec.ofVec ∘ F)
    Holdercut.holdercutDataSeminorm Q F ≤
      ENNReal.ofReal ((d : ℝ) * (3 : ℝ) ^ ((1 / 2 - β) * (m : ℝ)) * K.toReal) := by
  intro Q K
  let r : ℝ := (3 : ℝ) ^ m
  have hr : 0 < r := by dsimp [r]; positivity
  have hQ : Q = Metric.ball (holderTileCenter z k) (r / 2) := openCube_eq_supBall _ hr
  have hsub := holderTile_parent_subset z k
  have hexp : 0 ≤ 1 / 2 - β := by linarith
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd' : (d : ℝ) ^ (1 / 2 - β) ≤ d := by
    calc
      _ ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd (by linarith)
      _ = _ := Real.rpow_one _
  apply iSup_le
  intro x
  apply iSup_le
  intro hx
  apply iSup_le
  intro y
  apply iSup_le
  intro hy
  apply iSup_le
  intro hxy
  apply ENNReal.ofReal_le_ofReal
  let t := euclideanDist x y
  have ht : 0 < t := by
    rw [show t = euclideanDist x y from rfl, euclideanDist_eq_norm_sub_ofVec]
    have he := (HilbertVec.continuousLinearEquivVec d).symm.injective
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hxy (he h)))
  have hxyR : t ≤ d * r := by
    rw [hQ, Metric.mem_ball] at hx hy
    have hh := dist_triangle_right x y (holderTileCenter z k)
    change euclideanDist x y ≤ d * r
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    apply (HilbertVec.norm_ofVec_le_mul_norm _).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← dist_eq_norm]
    linarith only [hx, hy, hh]
  have hK := holderlocal_pair_load_pointwise (1 - β) F hF x (hsub hx) y (hsub hy)
  calc
    _ ≤ (K.toReal * t ^ (1 - β)) / t ^ (1 / 2 : ℝ) :=
      div_le_div_of_nonneg_right hK (Real.rpow_nonneg ht.le _)
    _ = K.toReal * t ^ (1 / 2 - β) := by
      rw [mul_div_assoc, ← Real.rpow_sub ht]
      congr 2
      ring
    _ ≤ K.toReal * ((d : ℝ) * r) ^ (1 / 2 - β) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hxyR hexp) ENNReal.toReal_nonneg
    _ ≤ _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) hr.le, show r = (3 : ℝ) ^ m from rfl,
        ← Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3)]
      rw [mul_comm (m : ℝ) (1 / 2 - β)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' (by positivity))
        ENNReal.toReal_nonneg).trans_eq (by ring)

/-- Comparing the two volume-normalized oscillations gives exactly the
factor `3^d` for the two-scale change. -/
theorem holderlocal_oscillation_on_parent {m : ℤ} {z : Vec d} (k : HolderTiles d m)
    (f : H1Function (openCube z ((3 : ℝ) ^ (m + 2)))) :
    normalizedCubeOscillation (openCube (holderTileCenter z k) ((3 : ℝ) ^ m)) f.toFun ≤
      (3 : ℝ) ^ d * normalizedCubeOscillation (openCube z ((3 : ℝ) ^ (m + 2))) f.toFun := by
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let y := holderTileCenter z k
  let Q := openCube y ((3 : ℝ) ^ m)
  have hsub := holderTile_parent_subset z k
  have hV (z : Vec d) (j : ℤ) :
      volume (openCube z ((3 : ℝ) ^ j)) = ENNReal.ofReal (((3 : ℝ) ^ j) ^ d) :=
    volume_openCube_side z (by positivity)
  have hQmeas : MeasurableSet Q := by
    change MeasurableSet (openCube y ((3 : ℝ) ^ m))
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball.measurableSet
  have hQfin : volume Q ≠ ⊤ := (hV y m).trans_ne ENNReal.ofReal_ne_top
  have hUfin : volume U ≠ ⊤ := (hV z (m + 2)).trans_ne ENNReal.ofReal_ne_top
  have hvolQ : (volume Q).toReal = ((3 : ℝ) ^ m) ^ d := by
    change (volume (openCube y ((3 : ℝ) ^ m))).toReal = _
    rw [hV, ENNReal.toReal_ofReal (by positivity)]
  have hvolU : (volume U).toReal = ((3 : ℝ) ^ (m + 2)) ^ d := by
    change (volume (openCube z ((3 : ℝ) ^ (m + 2)))).toReal = _
    rw [hV, ENNReal.toReal_ofReal (by positivity)]
  have hQpos : 0 < (volume Q).toReal := hvolQ.symm ▸ (by positivity)
  have hUpos : 0 < (volume U).toReal := hvolU.symm ▸ (by positivity)
  let : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQfin.lt_top⟩
  let : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUfin.lt_top⟩
  have hL : MemLp f.toFun 2 (volume.restrict U) := f.memL2
  have hLQ : MemLp f.toFun 2 (volume.restrict Q) :=
    hL.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hdiff := hL.sub (memLp_const (volumeAverage U f.toFun))
  have h := normalizedL2On_sub_average_le_of_subset hsub hQmeas hQpos hQfin hUpos
    (hLQ.integrable one_le_two) hLQ.integrable_sq hdiff.integrable_sq
  change normalizedCubeOscillation Q f.toFun ≤ Real.sqrt ((volume U).toReal /
    (volume Q).toReal) * normalizedCubeOscillation U f.toFun at h
  have hratio : (volume U).toReal / (volume Q).toReal = ((3 : ℝ) ^ d) ^ 2 := by
    rw [hvolU, hvolQ, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow]
    field_simp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hratio, Real.sqrt_sq (by positivity)] at h
  exact h

end SpontaneousStochasticity.Holderlocal
