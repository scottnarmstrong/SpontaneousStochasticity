module

public import SpontaneousStochasticity.Fractional.Gagliardo
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.LIntegral

/-! # The fractional energy estimate for bounded Hölder multiplication -/

public section

namespace SpontaneousStochasticity.Endpoint

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def decay (θ : ℝ) (x : E) : ℝ :=
  (‖x‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * θ))⁻¹

private noncomputable def majorant (θ β : ℝ) (x : E) : ℝ :=
  min 4 (‖x‖ ^ (2 * β)) * decay θ x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem majorant_nonneg (θ β : ℝ) (x : E) : 0 ≤ majorant θ β x := by
  unfold majorant decay
  positivity

private theorem integrable_majorant {θ β : ℝ} (hθ : 0 < θ) (hβ : θ < β) :
    Integrable (majorant θ β : E → ℝ) volume := by
  cases subsingleton_or_nontrivial E with
  | inl hE =>
    have hz : (majorant θ β : E → ℝ) = 0 := by
      funext x
      rw [Subsingleton.elim x (0 : E)]
      simp [majorant, decay, Real.zero_rpow (by linarith : 2 * β ≠ 0)]
    rw [hz]
    exact integrable_zero _ _ _
  | inr hE =>
    let d := Module.finrank ℝ E
    let F : ℝ → ℝ := fun r => min 4 (r ^ (2 * β)) * (r ^ ((d : ℝ) + 2 * θ))⁻¹
    change Integrable (fun x : E => F ‖x‖) volume
    apply (integrable_fun_norm_addHaar volume).mpr
    have hd : 1 ≤ d := Module.finrank_pos
    have hm : Measurable (fun r : ℝ => r ^ (d - 1) • F r) := by
      unfold F
      fun_prop
    have hform {r : ℝ} (hr : 0 < r) :
        r ^ (d - 1) • F r = min 4 (r ^ (2 * β)) * r ^ (-1 - 2 * θ) := by
      rw [smul_eq_mul, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
      unfold F
      rw [mul_left_comm, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
      congr 2
      ring
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
      ext r
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro hr
        exact (lt_or_ge r 1).imp (fun h => ⟨hr, h⟩) id
      · rintro (⟨hr, _⟩ | hr)
        · exact hr
        · exact zero_lt_one.trans_le hr
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hnear : IntegrableOn (fun r : ℝ => r ^ (2 * β - 1 - 2 * θ))
          (Set.Ioo 0 1) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff (t := 1) one_pos).mpr (by linarith)
      refine Integrable.mono' hnear hm.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 < r := hr.1
      rw [hform hr0, Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ r ^ (2 * β) * r ^ (-1 - 2 * θ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = _ := by rw [← Real.rpow_add hr0, show 2 * β + (-1 - 2 * θ) = 2 * β - 1 - 2 * θ by ring]
    · have hfar : IntegrableOn (fun r : ℝ => 4 * r ^ (-1 - 2 * θ)) (Set.Ioi 1) volume :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 4
      refine Integrable.mono' (hfar.congr_set_ae Ioi_ae_eq_Ici.symm)
        hm.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      rw [hform hr0, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_smul_sub_sq_le {b : E → ℝ} {M θ β : ℝ}
    (hb : ∀ x, ‖b x‖ ≤ M)
    (hbc : ∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β)
    (u : E → ℂ) (x y : E) :
    ‖b y • u y - b x • u x‖ ^ (2 : ℕ) * decay θ (y - x) ≤
      (2 * M ^ (2 : ℕ)) *
        (‖u y - u x‖ ^ (2 : ℕ) * decay θ (y - x) +
          ‖u x‖ ^ (2 : ℕ) * majorant θ β (y - x)) := by
  let A := ‖b y • (u y - u x)‖
  let B := ‖(b y - b x) • u x‖
  have he : b y • u y - b x • u x = b y • (u y - u x) + (b y - b x) • u x := by
    simp only [smul_sub, sub_smul]
    abel
  have hA : A ≤ M * ‖u y - u x‖ := by
    change ‖b y • (u y - u x)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
  have hB : B ^ (2 : ℕ) ≤
      M ^ (2 : ℕ) * ‖u x‖ ^ (2 : ℕ) * min 4 (‖y - x‖ ^ (2 * β)) := by
    have hb' : ‖b y - b x‖ ≤ 2 * M := by
      calc
        _ ≤ ‖b y‖ + ‖b x‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hb _) (hb _)
        _ = _ := (two_mul _).symm
    rw [show B = ‖b y - b x‖ * ‖u x‖ by exact norm_smul _ _, mul_pow,
      show M ^ (2 : ℕ) * ‖u x‖ ^ (2 : ℕ) * min 4 (‖y - x‖ ^ (2 * β)) =
        (M ^ (2 : ℕ) * min 4 (‖y - x‖ ^ (2 * β))) * ‖u x‖ ^ (2 : ℕ) by ring]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [mul_min_of_nonneg _ _ (sq_nonneg M)]
    apply le_min
    · refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq ?_
      ring
    · calc
        _ ≤ (M * ‖y - x‖ ^ β) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) (hbc x y) 2
        _ = _ := by
          rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg (y - x))]
          congr 2
          push_cast
          ring
  have hh : ‖b y • u y - b x • u x‖ ^ (2 : ℕ) ≤
      2 * (M ^ (2 : ℕ) * ‖u y - u x‖ ^ (2 : ℕ) +
        M ^ (2 : ℕ) * ‖u x‖ ^ (2 : ℕ) * min 4 (‖y - x‖ ^ (2 * β))) := by
    rw [he]
    calc
      _ ≤ (A + B) ^ (2 : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (A ^ (2 : ℕ) + B ^ (2 : ℕ)) := by nlinarith only [sq_nonneg (A - B)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add ((pow_le_pow_left₀ (norm_nonneg _) hA 2).trans_eq (mul_pow _ _ _)) hB)
        (by norm_num)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by unfold decay; positivity)
    _ = _ := by unfold majorant; ring

/-- The Hölder multiplier bound for the squared Gagliardo seminorm.
The coefficient's uniform and Hölder bounds can both be taken to be `M`. -/
theorem exists_fractionalEnergy_smul_le [SecondCountableTopology E]
    {θ β : ℝ} (hθ : 0 < θ) (hβ : θ < β) :
    ∃ J : ℝ≥0∞, J < ⊤ ∧ ∀ (b : E → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, ‖b x‖ ≤ M) → (∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) →
      ∀ u : E → ℂ, Measurable u →
        Fractional.fractionalEnergy θ volume (fun x => b x • u x) ≤
          ENNReal.ofReal (2 * M ^ (2 : ℕ)) *
            (Fractional.fractionalEnergy θ volume u +
              (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂volume) * J) := by
  let J := ∫⁻ x : E, ENNReal.ofReal (majorant θ β x) ∂volume
  have hJ : J < ⊤ := by
    have hi := (integrable_majorant (E := E) hθ hβ).hasFiniteIntegral
    exact (lintegral_congr (fun x => by
      rw [← ofReal_norm, Real.norm_of_nonneg (majorant_nonneg θ β x)])).trans_lt hi
  refine ⟨J, hJ, fun b M _hM hb hbc u hu => ?_⟩
  let D := fun x y : E => ‖u y - u x‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (decay θ (y - x))
  let R := fun x y : E => ‖u x‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (majorant θ β (y - x))
  have hmD : Measurable (Function.uncurry D) := by
    unfold D decay Function.uncurry
    fun_prop
  have hR (x : E) : (∫⁻ y : E, R x y ∂volume) = ‖u x‖ₑ ^ (2 : ℕ) * J := by
    calc
      _ = ‖u x‖ₑ ^ (2 : ℕ) * ∫⁻ y : E, ENNReal.ofReal (majorant θ β (y - x)) ∂volume :=
        lintegral_const_mul _ (by
          unfold majorant decay
          fun_prop)
      _ = _ := congrArg (fun z => ‖u x‖ₑ ^ (2 : ℕ) * z)
        (lintegral_sub_right_eq_self (fun y : E => ENNReal.ofReal (majorant θ β y)) x)
  have hdom (x y : E) : ‖b y • u y - b x • u x‖ₑ ^ (2 : ℕ) *
      ENNReal.ofReal (decay θ (y - x)) ≤ ENNReal.ofReal (2 * M ^ (2 : ℕ)) * (D x y + R x y) := by
    unfold D R
    have hp : 0 ≤ decay θ (y - x) := by unfold decay; positivity
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) hp)
      (mul_nonneg (sq_nonneg _) (majorant_nonneg θ β _)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M ^ (2 : ℕ))]
    exact ENNReal.ofReal_le_ofReal (norm_smul_sub_sq_le hb hbc u x y)
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (2 * M ^ (2 : ℕ)) *
        (D x y + R x y) ∂volume ∂volume :=
      lintegral_mono fun x => lintegral_mono (hdom x)
    _ = _ := by
      have hinner (x : E) :
          (∫⁻ y, ENNReal.ofReal (2 * M ^ (2 : ℕ)) * (D x y + R x y) ∂volume) =
            ENNReal.ofReal (2 * M ^ (2 : ℕ)) *
              ((∫⁻ y, D x y ∂volume) + ∫⁻ y, R x y ∂volume) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmD.of_uncurry_left]
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (Measurable.lintegral_prod_right hmD),
        show (∫⁻ x, ∫⁻ y, R x y ∂volume ∂volume) = (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂volume) * J by
          simp_rw [hR]
          exact lintegral_mul_const _ (hu.enorm.pow_const _)]
      rfl

end SpontaneousStochasticity.Endpoint
