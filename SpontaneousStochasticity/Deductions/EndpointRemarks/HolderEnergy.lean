module

public import SpontaneousStochasticity.Fractional.NormComparison
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The fractional energy of a compactly supported Hölder function -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open Filter FourierTransform MeasureTheory Set TemperedDistribution
open scoped ENNReal SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [Nontrivial E]

omit [SecondCountableTopology E] in
private theorem integrable_holder_radial {s β A B : ℝ} (hs : 0 < s) (hβ : s < β)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Integrable (fun h : E => min (A * ‖h‖ ^ (2 * β)) B /
      ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) volume := by
  let d := Module.finrank ℝ E
  let F : ℝ → ℝ := fun r => min (A * r ^ (2 * β)) B / r ^ ((d : ℝ) + 2 * s)
  change Integrable (fun h : E => F ‖h‖) volume
  apply (integrable_fun_norm_addHaar volume).2
  have hd : 1 ≤ d := Module.finrank_pos
  have hm : Measurable (fun r : ℝ => r ^ (d - 1) • F r) := by unfold F; fun_prop
  have hshape {r : ℝ} (hr : 0 < r) :
      r ^ (d - 1) • F r = min (A * r ^ (2 * β)) B * r ^ (-1 - 2 * s) := by
    rw [smul_eq_mul, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
    have hp : r ^ (-1 - 2 * s) = r ^ ((d : ℝ) - 1) / r ^ ((d : ℝ) + 2 * s) := by
      rw [show (-1 - 2 * s : ℝ) = ((d : ℝ) - 1) - ((d : ℝ) + 2 * s) by ring,
        Real.rpow_sub hr]
    rw [hp]
    unfold F
    ring
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext r
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hr => (lt_or_ge r 1).imp (fun h => ⟨hr, h⟩) id,
      fun h => h.elim And.left (zero_lt_one.trans_le ·)⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hnear : IntegrableOn (fun r : ℝ => A * r ^ (2 * (β - s) - 1)) (Ioo 0 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 * (β - s) - 1)
        (t := 1) one_pos).2 (by linarith)).const_mul A
    refine Integrable.mono' hnear hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr₀ : 0 < r := hr.1
    rw [hshape hr₀, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (A * r ^ (2 * β)) * r ^ (-1 - 2 * s) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hr.1]; congr 2; ring
  · have hfar : IntegrableOn (fun r : ℝ => B * r ^ (-1 - 2 * s)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul B
    refine Integrable.mono' (hfar.congr_set_ae Ioi_ae_eq_Ici.symm)
      hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hr₀ : 0 < r := zero_lt_one.trans_le hr
    rw [hshape hr₀, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

private theorem holder_energy_lt_top {s β H M : ℝ} (hs : 0 < s) (hβ : s < β)
    {f : E → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hbound : ∀ x, ‖f x‖ ≤ M)
    (hholder : ∀ x y, ‖f y - f x‖ ≤ H * ‖y - x‖ ^ β) :
    Fractional.fractionalEnergy s volume f < ⊤ := by
  let K := tsupport f
  let w (h : E) := ENNReal.ofReal ((‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))⁻¹)
  let a (h : E) := min (H ^ 2 * ‖h‖ ^ (2 * β)) ((2 * M) ^ 2)
  let F (x h : E) := ‖f (x + h) - f x‖ₑ ^ (2 : ℕ) * w h
  have hF : Measurable (Function.uncurry F) := by dsimp [Function.uncurry, F, w]; fun_prop
  have hr := integrable_holder_radial (E := E) hs hβ (sq_nonneg H) (sq_nonneg (2 * M))
  have htrans : Fractional.fractionalEnergy s volume f = ∫⁻ h, ∫⁻ x, F x h ∂volume ∂volume := by
    unfold Fractional.fractionalEnergy
    rw [← lintegral_lintegral_swap hF.aemeasurable]
    apply lintegral_congr
    intro x
    let g (y : E) := ‖f y - f x‖ₑ ^ (2 : ℕ) * w (y - x)
    have hg : Measurable g := by dsimp [g, w]; fun_prop
    rw [← (measurePreserving_add_left volume x).lintegral_comp hg]
    exact lintegral_congr fun h => by simp only [g, F, add_sub_cancel_left]
  rw [htrans]
  have hpt (x h : E) : ‖f (x + h) - f x‖ ^ (2 : ℕ) ≤ a h := by
    have h₁ := hholder x (x + h)
    rw [add_sub_cancel_left] at h₁
    have h₂ : ‖f (x + h) - f x‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith only [hbound (x + h), hbound x])
    refine le_min ?_ (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
    calc
      _ ≤ (H * ‖h‖ ^ β) ^ (2 : ℕ) := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg _), mul_comm β]; norm_num
  have hInt (h : E) : (∫⁻ x, F x h ∂volume) ≤
      (2 * volume K) * ENNReal.ofReal (a h /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    let S := K ∪ (fun x : E => x + h) ⁻¹' K
    have hKm : MeasurableSet K := isClosed_tsupport f |>.measurableSet
    have hSm : MeasurableSet S := hKm.union (hKm.preimage (measurable_id.add_const h))
    have hS : volume S ≤ 2 * volume K := by
      refine (measure_union_le _ _).trans_eq ?_
      rw [(measurePreserving_add_right volume h).measure_preimage hKm.nullMeasurableSet, two_mul]
    have hpt' (x : E) :
        F x h ≤ S.indicator (fun _ => ENNReal.ofReal (a h) * w h) x := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        unfold F
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hpt x h)) _
      · have hx₀ : x ∉ K := fun hh => hx (Or.inl hh)
        have hx₁ : x + h ∉ K := fun hh => hx (Or.inr hh)
        simp [indicator_of_notMem hx, F, image_eq_zero_of_notMem_tsupport hx₀,
          image_eq_zero_of_notMem_tsupport hx₁]
    calc
      _ ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal (a h) * w h) x ∂volume :=
        lintegral_mono hpt'
      _ = (ENNReal.ofReal (a h) * w h) * volume S := by
        rw [lintegral_indicator hSm, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by dsimp [a]; positivity)]
        exact (mul_le_mul_right hS (ENNReal.ofReal (a h) * w h)).trans_eq (mul_comm _ _)
  refine (lintegral_mono hInt).trans_lt ?_
  rw [lintegral_const_mul _ (by dsimp [a]; fun_prop)]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hc.isCompact.measure_lt_top) ?_
  refine (lintegral_mono (g := fun h => ‖a h /
    ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)‖ₑ) fun h => ?_).trans_lt hr.hasFiniteIntegral
  dsimp only
  rw [← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

omit [SecondCountableTopology E] [Nontrivial E] in
private theorem energy_congr_ae {f g : E → ℂ} (h : f =ᵐ[volume] g) (s : ℝ) :
    Fractional.fractionalEnergy s volume f = Fractional.fractionalEnergy s volume g := by
  unfold Fractional.fractionalEnergy
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- Compactly supported Hölder functions have a square-integrable Bessel
potential at every positive order strictly below the Hölder exponent and one. -/
theorem exists_holder_bessel {s β H : ℝ} (hs : 0 < s) (hs' : s < 1) (hβ : s < β)
    {f : E → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hholder : ∀ x y, ‖f y - f x‖ ≤ H * ‖y - x‖ ^ β) :
    ∃ (w v : Lp (α := E) ℂ 2 volume), (w : E → ℂ) =ᵐ[volume] f ∧
      besselPotential E ℂ s (Lp.toTemperedDistribution w) = Lp.toTemperedDistribution v := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  have hE := holder_energy_lt_top hs hβ hf hc hM hholder
  have hm : MemLp f 2 volume := hf.memLp_of_hasCompactSupport hc
  let w := hm.toLp f
  have hw : (w : E → ℂ) =ᵐ[volume] f := hm.coeFn_toLp
  obtain ⟨C, _, hC, hcomp⟩ := Fractional.exists_gagliardo_bessel_comparison (E := E) hs hs'
  let I := ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ (2 : ℕ)) ^ s) *
    ‖(𝓕 w) x‖ₑ ^ (2 : ℕ) ∂volume
  have hI : I < ⊤ := by
    refine (hcomp w).2.trans_lt (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨by finiteness, ?_⟩))
    rwa [energy_congr_ae hw s]
  have hrad : I ≤ ENNReal.ofReal (Real.sqrt I.toReal) ^ (2 : ℕ) := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hI.ne]
  obtain ⟨v, hv, _⟩ :=
    (Fractional.exists_besselPotential_eq_lp_norm_le_iff s w (Real.sqrt_nonneg _)).mpr hrad
  exact ⟨w, v, hw, hv⟩

end SpontaneousStochasticity.Deductions.EndpointRemarks
