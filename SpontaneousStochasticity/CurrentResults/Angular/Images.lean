module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Yaglom
import SpontaneousStochasticity.Domain.Close.SmoothMultiplier
import SpontaneousStochasticity.Yaglom.Local.Sobolev
import Mathlib.MeasureTheory.Function.Holder

/-! # Window multipliers and real tests in Bessel coordinates -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults.Angular

noncomputable section

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

/-- The order-q Bessel image of a real scalar test. -/
def Image (q : ℝ) (f : Vec d → ℝ) (v : L²) : Prop :=
  ∃ u : L², (∀ᵐ x ∂volume, u x = Complex.ofReal (f (WithLp.ofLp x))) ∧
    besselPotential E ℂ q (ι₂ u) = ι₂ v

variable {q s N : ℝ} {f g : Vec d → ℝ} {v w : Lp ℂ 2 (volume : Measure (EVec d))}

theorem image_exists (hf : HasSobolevNormLE q f N) : ∃ v : L², Image q f v ∧ ‖v‖ ≤ N := by
  obtain ⟨u, v, hu, hv, hn⟩ := hf
  exact ⟨v, ⟨u, hu, hv⟩, hn⟩

theorem image_inj : Function.Injective (ι₂ : L² → 𝓢'(E, ℂ)) :=
  LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot

theorem Image.unique (hv : Image q f v) (hw : Image q f w) : v = w := by
  obtain ⟨u, hu, hu'⟩ := hv
  obtain ⟨t, ht, ht'⟩ := hw
  have he : u = t := Lp.ext (by
    filter_upwards [hu, ht] with x hx hy
    exact hx.trans hy.symm)
  subst t
  exact image_inj (hu'.symm.trans ht')

theorem Image.le (hv : Image q f v) (hf : HasSobolevNormLE q f N) : ‖v‖ ≤ N := by
  obtain ⟨_, hw, hn⟩ := image_exists hf
  exact (hv.unique hw).symm ▸ hn

theorem Image.bound (hv : Image q f v) : HasSobolevNormLE q f ‖v‖ := by
  obtain ⟨u, hu, h⟩ := hv
  exact ⟨u, v, hu, h, le_rfl⟩

theorem Image.sub (hv : Image q f v) (hw : Image q g w) :
    Image q (fun x => f x - g x) (v - w) := by
  obtain ⟨u, hu, hu'⟩ := hv
  obtain ⟨t, ht, ht'⟩ := hw
  refine ⟨u - t, ?_, by rw [map_sub, map_sub, hu', ht', map_sub]⟩
  filter_upwards [Lp.coeFn_sub u t, hu, ht] with x h h₁ h₂
  rw [h, Pi.sub_apply, h₁, h₂, Complex.ofReal_sub]

theorem Image.add (hv : Image q f v) (hw : Image q g w) :
    Image q (fun x => f x + g x) (v + w) := by
  obtain ⟨u, hu, hu'⟩ := hv
  obtain ⟨t, ht, ht'⟩ := hw
  refine ⟨u + t, ?_, by rw [map_add, map_add, hu', ht', map_add]⟩
  filter_upwards [Lp.coeFn_add u t, hu, ht] with x h h₁ h₂
  rw [h, Pi.add_apply, h₁, h₂, Complex.ofReal_add]

theorem image_zero : Image q (fun _ : Vec d => 0) 0 := by
  refine ⟨0, ?_, by simp only [map_zero]⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
  simpa only [Complex.ofReal_zero, Pi.zero_apply] using hx

/-- The window and its directional derivatives act on the same Bessel space. -/
structure Window (q : ℝ) (χ : Vec d → ℝ) where
  T : L² →L[ℂ] L²
  D : Fin d → L² →L[ℂ] L²
  mul : ∀ {f v}, Image q f v → Image q (fun x => χ x * f x) (T v)
  grad : ∀ i, ∀ {f v}, Image q f v →
    Image q (fun x => f x * fderiv ℝ χ x (basisVec i)) (D i v)

private theorem zero_multiplier (b : E → ℝ) (hb : Continuous b) (hc : HasCompactSupport b) :
    ∃ T : L² →L[ℂ] L², ∀ u : L², ∀ᵐ x ∂volume, T u x = b x • u x := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hb
  have h : MemLp (fun x => Complex.ofReal (b x)) ∞ volume :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp hb).aestronglyMeasurable M
      (.of_forall fun x => (Complex.norm_real _).trans_le (hM x))
  let m := ContinuousLinearMap.mul ℂ ℂ
  refine ⟨m.holderL volume ∞ 2 2 (h.toLp _) , fun u => ?_⟩
  filter_upwards [m.coeFn_holder (r := 2) (h.toLp _) u, h.coeFn_toLp] with x hx he
  change m.holder 2 (h.toLp _) u x = _
  rw [hx, he, Complex.real_smul]
  rfl

private theorem multiplier (hq : 0 ≤ q) (hq' : q < 1)
    (b : Vec d → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hc : HasCompactSupport b) :
    ∃ T : L² →L[ℂ] L², ∀ {f v}, Image q f v → Image q (fun x => b x * f x) (T v) := by
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  rcases hq.eq_or_lt with he | hp
  · subst q
    obtain ⟨T, hT⟩ := zero_multiplier (b ∘ e) (hb.continuous.comp e.continuous)
      (hc.comp_homeomorph e.toHomeomorph)
    refine ⟨T, fun {f v} hv => ?_⟩
    obtain ⟨u, hu, h⟩ := hv
    rw [besselPotential_zero, ContinuousLinearMap.id_apply] at h
    have := image_inj h
    subst u
    refine ⟨T v, ?_, by rw [besselPotential_zero, ContinuousLinearMap.id_apply]⟩
    filter_upwards [hu, hT v] with x hx ht
    rw [ht, hx, Complex.real_smul, Complex.ofReal_mul]
    rfl
  · obtain ⟨T, hT⟩ := Domain.domain_smooth_bessel_multiplier hp hq' (b ∘ e)
      (hb.comp e.contDiff) (hc.comp_homeomorph e.toHomeomorph)
    refine ⟨T, fun {f v} hv => ?_⟩
    obtain ⟨u, hu, h⟩ := hv
    obtain ⟨w, hw, hw'⟩ := hT u v h
    refine ⟨w, ?_, hw'⟩
    filter_upwards [hu, hw] with x hx ht
    rw [ht, hx, Complex.real_smul, Complex.ofReal_mul]
    rfl

/-- Smooth compact windows and the constant one act by bounded operators,
including at order zero. -/
theorem window_exists (hq : 0 ≤ q) (hq' : q < 1)
    (χ : Vec d → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ ∨ χ = fun _ => 1) : Nonempty (Window q χ) := by
  rcases hc with hc | rfl
  · obtain ⟨T, hT⟩ := multiplier hq hq' χ hχ hc
    choose D hD using fun i : Fin d => multiplier hq hq' (fun x => fderiv ℝ χ x (basisVec i))
      ((hχ.fderiv_right (by simp)).clm_apply contDiff_const) (hc.fderiv_apply ℝ _)
    refine ⟨T, D, hT, fun i {f v} hv => ?_⟩
    simpa only [mul_comm] using hD i hv
  · refine ⟨ContinuousLinearMap.id ℂ _, fun _ => 0, fun {f v} hv => ?_, fun i {f v} _ => ?_⟩
    · simpa only [one_mul, ContinuousLinearMap.id_apply] using hv
    · simp [image_zero, fderiv_fun_const]

/-- A nonnegative order controls the real L² pairing, with integrability. -/
theorem Image.source (hq : 0 ≤ q) (hv : Image q f v) (g : WholeL2 d) :
    Integrable (fun x => g x * f x) ∧ |∫ x, g x * f x| ≤ ‖g‖ * ‖v‖ := by
  obtain ⟨u, w, hu, hw, hn⟩ := local_sobolev_lower hq hv.bound
  rw [besselPotential_zero, ContinuousLinearMap.id_apply] at hw
  have he : u = w := image_inj hw
  subst w
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  have hf : MemLp (f ∘ e) 2 volume :=
    MemLp.ae_eq (hu.mono fun x hx => by
      change Complex.re (u x) = f (e x)
      rw [hx, Complex.ofReal_re]; rfl) (Complex.reCLM.comp_memLp u)
  have hp := PiLp.volume_preserving_ofLp (ι := Fin d)
  have hfv : MemLp f 2 volume := hp.map_eq ▸
    e.toHomeomorph.measurableEmbedding.memLp_map_measure_iff.mpr hf
  have hfn : ‖hfv.toLp f‖ ≤ ‖v‖ := by
    rw [Lp.norm_toLp, ← eLpNorm_comp_measurePreserving hfv.aestronglyMeasurable hp]
    have heq : eLpNorm (f ∘ e) 2 volume = eLpNorm (⇑u) 2 volume := by
      apply eLpNorm_congr_norm_ae hf.aestronglyMeasurable (Lp.aestronglyMeasurable u)
      filter_upwards [hu] with x hx
      rw [hx, Complex.norm_real]
      rfl
    change (eLpNorm (f ∘ e) 2 volume).toReal ≤ _
    rw [heq, ← Lp.norm_def]
    exact hn
  revert g
  unfold WholeL2
  rw [Measure.restrict_univ]
  intro g
  refine ⟨(Lp.memLp g).integrable_mul hfv, ?_⟩
  have heq : (∫ x, g x * f x) = inner ℝ (hfv.toLp f) g := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfv.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  rw [heq, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hfn
    (norm_nonneg _)).trans_eq (mul_comm _ _))

end

end SpontaneousStochasticity.CurrentResults.Angular
