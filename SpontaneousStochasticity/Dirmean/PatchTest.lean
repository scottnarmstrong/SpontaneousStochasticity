module

public import SpontaneousStochasticity.Interfaces.Dirmean
public import SpontaneousStochasticity.PairingScaling.Normalize
import SpontaneousStochasticity.Dirmean.Bump
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Localizing the cell weight at the cutoff scale -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization Interfaces.Dirmean Pairing PairingScaling
open scoped ENNReal

/-- The uniform norm and the scaled derivative norm of the cell bump
are individually bounded by the stated test bound. -/
theorem dirichlet_bump_pointwise {d : ℕ} {j : ℤ} {C : ℝ} (hC : 0 ≤ C)
    {ψ : Vec d → ℝ} (hψ : isDirichletCellBump j C ψ) (x : Vec d) :
    |ψ x| ≤ C ∧ ‖HilbertVec.ofVec (fun i => fderiv ℝ ψ x (basisVec i))‖ ≤ C / (3 : ℝ) ^ j := by
  obtain ⟨_, _, _, _, _, h⟩ := hψ
  let A := ⨆ x, ENNReal.ofReal |ψ x|
  let B := ENNReal.ofReal ((3 : ℝ) ^ j) *
    ⨆ x, ENNReal.ofReal ‖HilbertVec.ofVec (fun i => fderiv ℝ ψ x (basisVec i))‖
  have hs : A + B ≤ ENNReal.ofReal C := h
  have ha : A ≤ ENNReal.ofReal C := (le_add_of_nonneg_right (show 0 ≤ B from zero_le)).trans hs
  have hb : B ≤ ENNReal.ofReal C := (le_add_of_nonneg_left (show 0 ≤ A from zero_le)).trans hs
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    exact (le_iSup (fun x => ENNReal.ofReal |ψ x|) x).trans
      ha
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (mul_le_mul_right (le_iSup (fun x =>
      ENNReal.ofReal ‖HilbertVec.ofVec (fun i => fderiv ℝ ψ x (basisVec i))‖) x) _).trans
        hb

/-- The weighted translate is a pairing test supported on the cutoff cube. -/
theorem dirichlet_bump_product_test {d : ℕ} {m k : ℤ} (hk : 0 ≤ k)
    {Cψ Cχ : ℝ} (hCψ : 0 ≤ Cψ) (hCχ : 0 ≤ Cχ)
    {ψ χ : Vec d → ℝ} (hψ : isDirichletCellBump (m + k) Cψ ψ)
    (hχ : isDirichletCellBump m Cχ χ) (z : Vec d) :
    let φ := fun x => ψ x * χ (x - z)
    ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ openCube z ((3 : ℝ) ^ m) ∧
      pairingTestSize m φ ≤ ENNReal.ofReal (3 * Cψ * Cχ) := by
  intro φ
  let χz := fun x => χ (x - z)
  have hc : ContDiff ℝ (⊤ : ℕ∞) χz := hχ.1.comp (contDiff_id.sub contDiff_const)
  have hsub : tsupport χz ⊆ openCube z ((3 : ℝ) ^ m) := by
    let H : Vec d ≃ₜ Vec d := Homeomorph.addRight (-z)
    have hpre : tsupport χz = H ⁻¹' tsupport χ := by
      change closure (Function.support χz) = H ⁻¹' closure (Function.support χ)
      rw [H.preimage_closure]
      congr 1
    intro x hx i hi
    have hh := hχ.2.2.1 (hpre ▸ hx) i hi
    change 0 - (2 / 3 * (3 : ℝ) ^ m) / 2 < x i - z i ∧
      x i - z i < 0 + (2 / 3 * (3 : ℝ) ^ m) / 2 at hh
    change z i - (3 : ℝ) ^ m / 2 < x i ∧ x i < z i + (3 : ℝ) ^ m / 2
    have hm : 0 < (3 : ℝ) ^ m := by positivity
    constructor <;> linarith only [hh.1, hh.2, hm]
  refine ⟨(hψ.1.mul hc).of_le (by simp), hψ.2.1.mul_right, tsupport_mul_subset_right.trans hsub, ?_⟩
  let G (f : Vec d → ℝ) (x : Vec d) := fun i => fderiv ℝ f x (basisVec i)
  have hsize (x : Vec d) : |φ x| ≤ Cψ * Cχ := by
    change |ψ x * χ (x - z)| ≤ _
    rw [abs_mul]
    exact mul_le_mul ((dirichlet_bump_pointwise hCψ hψ x).1)
      ((dirichlet_bump_pointwise hCχ hχ (x - z)).1) (abs_nonneg _) hCψ
  have hchain (x : Vec d) : G χz x = G χ (x - z) := by
    funext i
    dsimp only [G, χz]
    rw [fderiv_comp_sub]
  have hG (x : Vec d) : G φ x = ψ x • G χz x + χz x • G ψ x := by
    funext i
    change fderiv ℝ (ψ * χz) x (basisVec i) = _
    rw [fderiv_mul (hψ.1.differentiable (by simp) x) (hc.differentiable (by simp) x)]
    rfl
  have hpow : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + k) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hg (x : Vec d) : ‖HilbertVec.ofVec (G φ x)‖ ≤ 2 * (Cψ * Cχ) / (3 : ℝ) ^ m := by
    have hχz := dirichlet_bump_pointwise hCχ hχ (x - z)
    have hψx := dirichlet_bump_pointwise hCψ hψ x
    have hψg : ‖HilbertVec.ofVec (G ψ x)‖ ≤ Cψ / (3 : ℝ) ^ m :=
      hψx.2.trans (div_le_div_of_nonneg_left hCψ (by positivity) hpow)
    rw [hG, show HilbertVec.ofVec (ψ x • G χz x + χz x • G ψ x) =
        ψ x • HilbertVec.ofVec (G χz x) + χz x • HilbertVec.ofVec (G ψ x) by
      exact map_add (HilbertVec.continuousLinearEquivVec d).symm _ _]
    calc
      _ ≤ ‖ψ x • HilbertVec.ofVec (G χz x)‖ + ‖χz x • HilbertVec.ofVec (G ψ x)‖ := norm_add_le _ _
      _ ≤ Cψ * (Cχ / (3 : ℝ) ^ m) + Cχ * (Cψ / (3 : ℝ) ^ m) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hchain]
        exact add_le_add (mul_le_mul hψx.1 hχz.2 (norm_nonneg _) hCψ)
          (mul_le_mul hχz.1 hψg (norm_nonneg _) hCχ)
      _ = _ := by ring
  have hsup : (⨆ x, ENNReal.ofReal |φ x|) ≤ ENNReal.ofReal (Cψ * Cχ) :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (hsize x)
  have hgsup : (⨆ x, ENNReal.ofReal (euclideanNorm (G φ x))) ≤
      ENNReal.ofReal (2 * (Cψ * Cχ) / (3 : ℝ) ^ m) := by
    apply iSup_le
    intro x
    rw [euclideanNorm_eq_norm_ofVec]
    exact ENNReal.ofReal_le_ofReal (hg x)
  change _ + ENNReal.ofReal ((3 : ℝ) ^ m) * (⨆ x, ENNReal.ofReal (euclideanNorm (G φ x))) ≤ _
  refine (add_le_add hsup (mul_le_mul_right hgsup _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg hCψ hCχ) (by positivity)]
  congr 1
  field_simp
  ring

/-- The finite patch set suffices for the partition on the support of the
large cell weight. -/
theorem dirichlet_bump_product_partition {d : ℕ} (T : Finset (Fin d → ℤ))
    {m k : ℤ} {Cψ Cχ : ℝ} {ψ χ : Vec d → ℝ}
    (hψ : isDirichletCellBump (m + k) Cψ ψ) (hχ : isDirichletCellBump m Cχ χ) :
    let z := fun l : Fin d → ℤ => (3 : ℝ) ^ (m - 1) • fun i => (l i : ℝ)
    let W := openCube (0 : Vec d) ((2 / 3) * (3 : ℝ) ^ (m + k))
    (∀ l, (openCube (z l) ((3 : ℝ) ^ m) ∩ W).Nonempty → l ∈ T) →
      ∀ x, (∑ l ∈ T, ψ x * χ (x - z l)) = ψ x := by
  classical
  intro z W hT x
  by_cases hx : ψ x = 0
  · simp [hx]
  have hW : x ∈ W := hψ.2.2.1 (subset_tsupport _ hx)
  rw [← Finset.mul_sum]
  have hpart := hχ.2.2.2.2.1 x
  change (∑' l, χ (x - z l)) = 1 at hpart
  rw [tsum_eq_sum (L := .unconditional _) (s := T)] at hpart
  · rw [hpart, mul_one]
  · intro l hl
    by_contra! hne
    apply hl
    refine hT l ⟨x, ?_, hW⟩
    intro i hi
    have hs := hχ.2.2.1 (subset_tsupport _ hne) i hi
    change 0 - (2 / 3 * (3 : ℝ) ^ m) / 2 < x i - z l i ∧
      x i - z l i < 0 + (2 / 3 * (3 : ℝ) ^ m) / 2 at hs
    change z l i - (3 : ℝ) ^ m / 2 < x i ∧ x i < z l i + (3 : ℝ) ^ m / 2
    have hm : 0 < (3 : ℝ) ^ m := by positivity
    constructor <;> linarith only [hs.1, hs.2, hm]

end SpontaneousStochasticity.Dirmean
