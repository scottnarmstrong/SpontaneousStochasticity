module

public import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Bounded localization on the Fourier L² carrier -/

public section

namespace SpontaneousStochasticity.Domain

open CurrentOperatorLimit Filter Function Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Multiplication by a bounded continuous scalar supported in the domain
is a continuous real-linear map from restricted L² to the Euclidean
Fourier carrier. Its operator norm is at most the supremum bound. -/
theorem domain_cutoff_l2 {G : Set (Vec d)} (hG : MeasurableSet G) (b : Vec d → ℝ)
    (hb : Continuous b) (hs : support b ⊆ G) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖b x‖ ≤ M) :
    ∃ T : ScalarL2 G →L[ℝ] L², ‖T‖ ≤ M ∧
      ∀ u : ScalarL2 G, ∀ᵐ x ∂(volume : Measure E),
        T u x = Complex.ofReal (b (WithLp.ofLp x) * u (WithLp.ofLp x)) := by
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let a := fun x : E => b (e x)
  have ha : Continuous a := hb.comp (PiLp.continuous_ofLp 2 _)
  let v (u : ScalarL2 G) := oplimitZeroExtendL2 hG u
  let g (u : ScalarL2 G) (x : E) := a x • v u x
  have hpt (u : ScalarL2 G) (x : E) : ‖g u x‖ ≤ M * ‖v u x‖ := by
    change ‖a x • v u x‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
  have hmem (u : ScalarL2 G) : MemLp (g u) 2 volume :=
    (Lp.memLp (v u)).of_le_mul (ha.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      (.of_forall (hpt u))
  let p (u : ScalarL2 G) : L² := (hmem u).toLp (g u)
  have hp (u : ScalarL2 G) : ⇑(p u) =ᵐ[volume]
      (fun x : E => Complex.ofReal (b (e x) * u (e x))) := by
    filter_upwards [(hmem u).coeFn_toLp, oplimitZeroExtendL2_ae hG u] with x hx hx'
    rw [hx]
    change a x • v u x = _
    rw [show v u x = _ from hx', Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    change b (e x) * (G.indicator (⇑u)) (e x) = _
    by_cases h : e x ∈ G
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, show b (e x) = 0 from notMem_support.mp (fun h' => h (hs h')), mul_zero, zero_mul]
  have transfer {f g : Vec d → ℝ} (h : f =ᵐ[volume.restrict G] g) :
      (fun x : E => b (e x) * f (e x)) =ᵐ[volume] (fun x : E => b (e x) * g (e x)) := by
    filter_upwards [he.quasiMeasurePreserving.ae_eq_comp
      ((ae_eq_restrict_iff_indicator_ae_eq hG).mp h)] with x hx
    by_cases hxG : e x ∈ G
    · change G.indicator f (e x) = G.indicator g (e x) at hx
      rw [indicator_of_mem hxG, indicator_of_mem hxG] at hx
      rw [hx]
    · have hzero : b (e x) = 0 := notMem_support.mp (fun h' => hxG (hs h'))
      rw [hzero, zero_mul, zero_mul]
  let T₀ : ScalarL2 G →ₗ[ℝ] L² :=
    { toFun := p
      map_add' := fun u u' => by
        apply Lp.ext
        filter_upwards [hp (u + u'), hp u, hp u', Lp.coeFn_add (p u) (p u'),
          transfer (Lp.coeFn_add u u')] with x h₁ h₂ h₃ h₄ h₅
        change p (u + u') x = (p u + p u') x
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, ← Complex.ofReal_add]
        exact congrArg Complex.ofReal (h₅.trans (mul_add ..))
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [hp (c • u), hp u, Lp.coeFn_smul c (p u),
          transfer (Lp.coeFn_smul c u)] with x h₁ h₂ h₃ h₄
        change p (c • u) x = (c • p u) x
        rw [h₁, h₃, Pi.smul_apply, h₂, Complex.real_smul, ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (h₄.trans (mul_left_comm ..)) }
  have hn (u : ScalarL2 G) : ‖T₀ u‖ ≤ M * ‖u‖ := by
    change ‖p u‖ ≤ _
    rw [Lp.norm_toLp, ← norm_oplimitZeroExtendL2 hG u, Lp.norm_def, ← ENNReal.toReal_ofReal hM,
      ← ENNReal.toReal_mul]
    apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmem u).aestronglyMeasurable (.of_forall (hpt u)) _
  exact ⟨T₀.mkContinuous M hn, T₀.mkContinuous_norm_le hM hn, hp⟩

end SpontaneousStochasticity.Domain
