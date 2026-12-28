module

public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Remainder
import SpontaneousStochasticity.Perturb.HolderCalculus

/-! # Interior bounds for the conditional equation -/

@[expose] public section
noncomputable section

namespace SpontaneousStochasticity.BlockExpansion.ConditionalGradient

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Pairing Perturb Algsuperdiff.Section4.Support

def ratio (d : ℕ) := ((3 : ℝ) ^ 2) ^ d
def loss (d : ℕ) := ratio d ^ (1 / (2 : ℝ≥0∞)).toReal

lemma ratio_pos (d : ℕ) : 0 < ratio d := by unfold ratio; positivity
lemma loss_pos (d : ℕ) : 0 < loss d := by
  exact Real.rpow_pos_of_pos (ratio_pos d) _

lemma ratio_eq (d : ℕ) (m : ℤ) :
    (volume (cube (0 : Vec d) (m+1)))⁻¹ =
      ENNReal.ofReal (ratio d) * (volume (cube (0 : Vec d) (m+3)))⁻¹ := by
  have he : volume (cube (0 : Vec d) (m+3)) =
      ENNReal.ofReal (ratio d) * volume (cube (0 : Vec d) (m+1)) := by
    rw [vol, vol, ← ENNReal.ofReal_mul (ratio_pos d).le]
    unfold ratio
    rw [← mul_pow, show m + 3 = 2 + (m+1) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  rw [he, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (ratio_pos d)).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (ratio_pos d)).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Restricting the energy by two scales costs the square root of the volume ratio. -/
lemma energy_le (m : ℤ) (ν s : ℝ) (g : Vec d → Vec d) :
    energy ν s (cube 0 (m+1)) g ≤
      ENNReal.ofReal (loss d) * energy ν s (cube 0 (m+3)) g := by
  unfold energy spatialL2
  rw [ratio_eq, mul_smul, eLpNorm_smul_measure_of_ne_zero
    (ENNReal.ofReal_pos.mpr (ratio_pos d)).ne', smul_eq_mul, loss,
    ENNReal.ofReal_rpow_of_nonneg (ratio_pos d).le ENNReal.toReal_nonneg, mul_left_comm]
  exact mul_le_mul_right (mul_le_mul_right (eLpNorm_mono_measure _
    (by
      apply Measure.le_iff.mpr
      intro S _
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_mono
        (nested m (by norm_num : (1 : ℤ) ≤ 3)) le_rfl S) _)) _) _

variable (b : Expansion hP) {β C : ℝ} {ζ : Vec d → ℝ}
  {w : ShellSequence d → Vec d → ℝ} {g F : ShellSequence d → Vec d → Vec d}

abbrev rough (β : ℝ) (w : ShellSequence d → Vec d → ℝ)
    (g : ShellSequence d → Vec d → Vec d) := b.Y β 3 w g 0
abbrev load (β : ℝ) (F : ShellSequence d → Vec d → Vec d) (ω : ShellSequence d) :=
  loadSize b.m β b.s (b.Q 3) (F ω)

lemma load_finite {ω : ShellSequence d} (hf : load b β F ω < ∞) :
    pairingHolderSeminormOn (b.Q 3) (1-β) (HilbertVec.ofVec ∘ F ω) < ∞ := by
  have hs : 0 < b.s := (effectiveDiffusivity P hP b.m b.ν).property
  exact factor_finite (by positivity) hf

lemma flux_pointwise {M D : ℝ} {ω : ShellSequence d} (hc : 0 < C) (hd : 0 ≤ D)
    (hl : LocalBounds ζ b.m β b.ν b.s C M D 0 (b.a ω))
    (hs : Solves (b.a ω) (b.Q 5) (w ω) (g ω) (F ω)) (hf : load b β F ω < ∞) :
    ‖b.J ζ g ω‖ₑ ≤
      ENNReal.ofReal (C * loss d) * (ENNReal.ofReal D * rough b β w g ω) +
      ENNReal.ofReal C * ((1 + ENNReal.ofReal D * ENNReal.ofReal D) * load b β F ω) := by
  obtain ⟨u,_,hg,hu⟩ := exact_solution (restrict_solution hs (open_cube _ _)
    (nested b.m (by norm_num : (1 : ℤ) ≤ 5)))
  have he := hl.2.1 u (F ω) ⟨(perturb_holder_mono
    (inner b.m (by norm_num : (1 : ℤ) < 3))).trans_lt (load_finite b hf), hu⟩
  rw [hg] at he
  refine he.trans (add_le_add ?_ ?_)
  · have hb : energy b.ν b.s (b.Q 3) (g ω) ≤ rough b β w g ω := le_add_right le_rfl
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul hc.le, mul_assoc, mul_assoc]
    apply mul_le_mul_right
    rw [mul_left_comm]
    exact mul_le_mul_right ((energy_le _ _ _ _).trans (mul_le_mul_right hb _)) _
  · rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_add zero_le_one (sq_nonneg _),
      ENNReal.ofReal_one, sq, ENNReal.ofReal_mul hd, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
      (perturb_holder_mono (nested b.m (by norm_num : (1 : ℤ) ≤ 3))) _) _) _

lemma interior_pointwise {M D : ℝ} {ω : ShellSequence d} (hb : β ≤ 1)
    (hl : LocalBounds ζ b.m β b.ν b.s C M D 0 (b.a ω))
    (hs : Solves (b.a ω) (b.Q 5) (w ω) (g ω) (F ω)) (hf : load b β F ω < ∞)
    (hw : ContinuousOn (w ω) (closure (b.Q 5))) (hF : ContinuousOn (F ω) (closure (b.Q 5))) :
    b.Y β 1 w g F ω ≤ ENNReal.ofReal M *
      (spatialL2 (b.Q 2) (smooth ζ b.m (g ω)) + ENNReal.ofReal D * rough b β w g ω +
        load b β F ω) := by
  obtain ⟨u,hu,hg,hs⟩ := exact_solution (restrict_solution hs (open_cube _ _)
    (nested b.m (by norm_num : (3 : ℤ) ≤ 5)))
  have hc : ContinuousOn (HilbertVec.ofVec ∘ F ω) (closure (b.Q 3)) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp_continuousOn
      (hF.mono (closure_mono (nested b.m (by norm_num : (3 : ℤ) ≤ 5))))
  have hk := (extend (sub_nonneg.mpr hb) hc).trans_lt (load_finite b hf)
  obtain ⟨v,hv,he,h⟩ := hl.2.2 1 (Or.inl rfl) u (F ω) ⟨hk, hs⟩
  change v =ᵐ[volume.restrict (b.Q 1)] u.toFun at he
  rw [hu] at he
  have ho : IsOpen (b.Q 1) := open_cube _ _
  have hx := Measure.eqOn_open_of_ae_eq he ho (hv.mono subset_closure)
    (hw.mono ((nested b.m (by norm_num : (1 : ℤ) ≤ 5)).trans subset_closure))
  unfold localSize holderPairNorm at h
  rw [hg, holder_eq hx] at h
  refine h.trans (mul_le_mul_right (add_le_add_left ?_ _) _)
  exact add_le_add_right (mul_le_mul_right (le_add_right le_rfl) _) _

def kConst (C : ℝ) := C * (24 : ℝ) ^ 2

lemma kPos (hc : 0 < C) : 0 < kConst C := by unfold kConst; positivity

def jConst (d : ℕ) (C E : ℝ) :=
  C * loss d * (kConst C * E) + C * ((1 + kConst C * kConst C) * E)

lemma jPos {E : ℝ} (d : ℕ) (hc : 0 < C) (he : 0 < E) : 0 < jConst d C E := by
  have := loss_pos d
  have := kPos hc
  unfold jConst
  positivity

def yConst (C E S : ℝ) := C * (S + kConst C * E + E)

lemma yPos {E S : ℝ} (hc : 0 < C) (he : 0 < E) (hs : 0 < S) : 0 < yConst C E S := by
  have := kPos hc
  unfold yConst
  positivity

structure LocalData (ζ : Vec d → ℝ) (β C E : ℝ) (w : ShellSequence d → Vec d → ℝ)
    (g F : ShellSequence d → Vec d → Vec d) (M D : ShellSequence d → ℝ) : Prop where
  equation : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (w ω) (g ω) (F ω)
  crude : Moment P 8 (E * Real.sqrt γ) (rough b β w g)
  forcing : Moment P 12 (E * γ * Real.sqrt b.h) (load b β F)
  positive : ∀ ω, 1 ≤ M ω ∧ 0 ≤ D ω
  mult : Moment P 64 C M
  defect : Moment P 24 (kConst C * Real.sqrt γ) D
  bounds : ∀ᵐ ω ∂P.toMeasure, LocalBounds ζ b.m β b.ν b.s C (M ω) (D ω) 0 (b.a ω)

variable {E S : ℝ} {M D : ShellSequence d → ℝ}

lemma mixed (hg : 0 < γ) (hc : 0 < C) (he : 0 < E)
    (h : LocalData b ζ β C E w g F M D) :
    Moment P 6 (kConst C * E * γ * Real.sqrt b.h)
      (fun ω => ENNReal.ofReal (D ω) * rough b β w g ω) := by
  have hk := kPos hc
  refine raise (times (of_nonneg h.defect (fun ω => (h.positive ω).2)) h.crude
    (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_
  have hw : 1 ≤ Real.sqrt b.h := Real.one_le_sqrt.mpr (width b)
  calc
    _ = kConst C * E * γ := by
      linear_combination kConst C * E * Real.sq_sqrt hg.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hw

/-- The flux estimate in Lemma 4.13 combines the crude eighth moment of the
conditional energy and the twelfth moment of the conditional load. -/
lemma flux_moment (hg : 0 < γ) (hg' : γ ≤ 1) (hc : 0 < C) (he : 0 < E)
    (h : LocalData b ζ β C E w g F M D) (hm : AEStronglyMeasurable (b.J ζ g) P.toMeasure) :
    Moment P 6 (jConst d C E * γ * Real.sqrt b.h) (b.J ζ g) := by
  have hk := kPos hc
  have hl := loss_pos d
  have hd := raise (of_nonneg h.defect (fun ω => (h.positive ω).2))
    (mul_le_of_le_one_right hk.le (Real.sqrt_le_one.mpr hg'))
  have hsq := times (r := 12) hd hd hk.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsum := plus (one P (by norm_num : (0 : ℝ) < 12)) hsq (by norm_num) zero_le_one
    (by positivity)
  have hprod := times (r := 6) hsum h.forcing (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht := plus (scale (mixed b hg hc he h) (mul_pos hc hl).le) (scale hprod hc.le)
    (by norm_num) (by positivity) (by positivity)
  refine raise (bound ht hm ?_) ?_
  · filter_upwards [h.equation, h.bounds, fin h.forcing (by norm_num)] with ω hu hb hf
    exact flux_pointwise b hc (h.positive ω).2 hb hu hf
  · unfold jConst
    exact le_of_eq (by ring)

/-- Applying Lemma 4.13 to the conditional equation yields the improved
fourth moment of the local size in Proposition 5.1. -/
lemma interior_moment (hg : 0 < γ) (hc : 0 < C) (he : 0 < E) (hs : 0 < S) (hb : β ≤ 1)
    (h : LocalData b ζ β C E w g F M D) (hw : b.MeanPair w g F)
    (hz : Moment P 6 (S * γ * Real.sqrt b.h)
      (fun ω => spatialL2 (b.Q 2) (smooth ζ b.m (g ω)))) :
    Moment P 4 (yConst C E S * γ * Real.sqrt b.h) (b.Y β 1 w g F) := by
  have hk := kPos hc
  have hm := lower (of_nonneg h.mult (fun ω => zero_le_one.trans (h.positive ω).1))
    (by norm_num : (12 : ℝ) ≤ 64)
  have h₁ := plus hz (mixed b hg hc he h) (by norm_num) (by positivity) (by positivity)
  have h₂ := plus h₁ (lower h.forcing (by norm_num)) (by norm_num) (by positivity) (by positivity)
  have ht := times (r := 4) hm h₂ hc.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine raise (bound ht (local_meas b hb hw) ?_) ?_
  · filter_upwards [h.equation, h.bounds, fin h.forcing (by norm_num), hw.2.2.1]
      with ω hu hl hf hcont
    exact interior_pointwise b hb hl hu hf hcont.1 hcont.2
  · unfold yConst
    exact le_of_eq (by ring)

end SpontaneousStochasticity.BlockExpansion.ConditionalGradient
