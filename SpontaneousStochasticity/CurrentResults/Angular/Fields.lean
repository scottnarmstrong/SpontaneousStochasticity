module

public import SpontaneousStochasticity.CurrentResults.Angular.Pairings
import SpontaneousStochasticity.CurrentResults.Angular.Translation
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import SpontaneousStochasticity.Yaglom.Local.Sobolev

/-! # Continuous fields on the whole separation space -/

@[expose] public section

namespace SpontaneousStochasticity.CurrentResults.Angular

noncomputable section

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)

variable {q s N A G : ℝ} {χ f h : Vec d → ℝ} {a : CurrentImage d}
  {g : WholeL2 d} {v w : Lp ℂ 2 (volume : Measure (EVec d))}

/-- Translation in Euclidean separation coordinates. -/
def shift (f : Vec d → ℝ) (y : E) (x : Vec d) := f (x + WithLp.ofLp y)

theorem shift_zero (f : Vec d → ℝ) : shift f 0 = f := by
  funext x
  exact congrArg f (add_zero x)

/-- Bessel images of all translates of a single scalar. -/
def Orbit (q : ℝ) (f : Vec d → ℝ) (V : E → L²) := ∀ y, Image q (shift f y) (V y)

theorem orbit_exists (hf : HasSobolevNormLE q f N) : ∃ V, Orbit q f V := by
  choose V hV _ using fun y => image_exists ((hasSobolevNormLE_translate_iff q N f y).mpr hf)
  exact ⟨V, hV⟩

namespace Window

variable (M : Window q χ)

/-- The increment removes the flux at zero separation. -/
def flux (a : CurrentImage d) (V : E → L²) (y : E) := M.vec a (V y) - M.vec a (V 0)

def scalar (a : CurrentImage d) (g : WholeL2 d) (f : Vec d → ℝ) (V : E → L²) (y : E) :=
  M.rhs a g (shift f y) (V y)

/-- The translated pairings realize the prescribed flux and source at every point. -/
theorem fields (M : Window (1 - s) χ) (hq : 0 ≤ 1 - s)
    (a : CurrentImage d) (g W : WholeL2 d) {V : E → L²} (hV : Orbit (1 - s) W V) :
    AngularFields s a g W χ (M.flux a V) (M.scalar a g W V) := by
  intro y
  have h₀ : Image (1 - s) (⇑W) (V 0) := shift_zero (⇑W) ▸ hV 0
  refine ⟨fun i => ?_, (M.source hq g (hV y)).1, M.correction a (V y), ?_, rfl⟩
  · rw [flux, M.vec_sub]
    exact dual_single i (M.mul ((hV y).sub h₀))
  · exact dual_of_images (fun i => M.grad i (hV y))

/-- Uniform two-point constant, including the Fourier normalization. -/
def constant (A G s : ℝ) : ℝ :=
  M.cost A G * (2 * (2 * Real.pi) ^ (2 * s - 1))

/-- Translation from order s to order 1 − s gives exponent 2s − 1. -/
theorem estimate (M : Window (1 - s) χ) (hs : 1 / 2 < s) (hs' : s ≤ 1)
    (ha : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ A) (hg : ‖g‖ ≤ G)
    (hf : HasSobolevNormLE s f N) {V : E → L²} (hV : Orbit (1 - s) f V) :
    AngularEstimate s (M.constant A G s) N (M.flux a V) (M.scalar a g f V) := by
  intro y z
  unfold flux scalar
  rw [sub_sub_sub_cancel_right]
  refine (M.difference (sub_nonneg.mpr hs') ha hg (hV y) (hV z)
    (translate_difference hs hs' f hf y z)).trans_eq ?_
  simp only [constant, mul_assoc]
  rfl

/-- An error in the positive test norm gives a uniform error in both fields. -/
theorem compare (hq : 0 ≤ q) (ha : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ A) (hg : ‖g‖ ≤ G)
    {V U : E → L²} (hV : Orbit q f V) (hU : Orbit q h U)
    (he : HasSobolevNormLE q (fun x => f x - h x) N) (y : E) :
    ‖M.flux a V y - M.flux a U y‖ ≤ 2 * M.cost A G * N ∧
    ‖M.scalar a g f V y - M.scalar a g h U y‖ ≤ 2 * M.cost A G * N := by
  have hb (z : E) := M.difference hq ha hg (hV z) (hU z)
    ((hasSobolevNormLE_translate_iff q N _ z).mpr he)
  have hc (z : E) := (le_add_of_nonneg_right (abs_nonneg _)).trans (hb z)
  have hn := (norm_nonneg _).trans (hc y)
  rw [mul_assoc, two_mul]
  constructor
  · unfold flux
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add (hc y) (hc 0))
  · rw [Real.norm_eq_abs]
    exact ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb y)).trans
      (le_add_of_nonneg_right hn)

end Window

/-- The positive translation exponent gives continuity of both fields. -/
theorem fields_continuous {F : E → E} {B : E → ℝ} {C : ℝ}
    (hs : 1 / 2 < s) (he : AngularEstimate s C N F B) : Continuous F ∧ Continuous B := by
  have hp : 0 < 2 * s - 1 := by linarith
  have hl (y : E) : Tendsto (fun z => C * ‖z - y‖ ^ (2 * s - 1) * N) (𝓝 y) (𝓝 0) := by
    have hc : Continuous (fun z : E => C * ‖z - y‖ ^ (2 * s - 1) * N) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
        fun _ => Or.inr hp.le)).mul continuous_const
    simpa only [sub_self, norm_zero, Real.zero_rpow hp.ne', mul_zero, zero_mul] using hc.tendsto y
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun z => (le_add_of_nonneg_right (abs_nonneg _)).trans (he z y)) (hl y))
  · apply continuous_iff_continuousAt.mpr
    intro y
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) (hl y)
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (he z y)

end

end SpontaneousStochasticity.CurrentResults.Angular
