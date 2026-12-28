module

public import SpontaneousStochasticity.Deductions.Commutator.Coefficient
public import SpontaneousStochasticity.Endpoint.ScaleAlgebra
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The two commutator regimes of Lemma 10.8 -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

theorem comm_add {a b c : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hb : Continuous b) (hs : Continuous c) (v : L²) :
    comm a (b+c) v = comm a b v + comm a c v := by
  ext x
  have hg := (Lp.memLp v).locallyIntegrable (by norm_num)
  have hi {p : E → ℝ} (hp : Continuous p) :
      Integrable (fun y => (a (x-y) * (p y - p x)) • v y) volume :=
    hg.integrable_smul_left_of_hasCompactSupport
      ((ha.comp (show Continuous (fun z : E => x-z) by fun_prop)).mul (hp.sub continuous_const))
      ((hc.comp_homeomorph (Homeomorph.subLeft x)).mul_right (f' := fun y => p y - p x))
  simp only [comm, Pi.add_apply, ← integral_add (hi hb) (hi hs)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← add_smul]
  congr 1
  ring

theorem convolution_bound {a b : E → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    (hb : Continuous b) (u : L²) {D : ℝ} (hD : 0 ≤ D) (h : ∀ x, ‖b x‖ ≤ D) :
    let f := a ⋆[mulℝ, volume] fun y => b y • u y
    MemLp f 2 volume ∧ lpNorm f 2 volume ≤ D * (∫ y, ‖a y‖) * ‖u‖ := by
  intro f
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hf : Continuous f := hc.continuous_convolution_left mulℝ ha (hu.continuous_smul hb)
  have hd : HasCompactSupport (fun y => D * ‖a y‖) := hc.norm.mul_left
  have he : (∫ y, ‖D * ‖a y‖‖) = D * ∫ y, ‖a y‖ := by
    simp only [norm_mul, Real.norm_of_nonneg hD, norm_norm, integral_const_mul]
  rw [← he]
  apply young_bound (continuous_const.mul ha.norm) hd u hf.aestronglyMeasurable
  intro x
  unfold f
  rw [convolution_lsmul_swap]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
  · exact (hd.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) (continuous_const.mul ha.norm)
      ((Lp.memLp u).norm.locallyIntegrable (by norm_num)) x).integrable_swap
  · filter_upwards with y
    simp only [Pi.mul_apply, norm_smul, ← mul_assoc, mul_comm D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _)) (norm_nonneg _)

theorem low {a b : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 1) (hn : ∀ x, 0 ≤ a x) (hi : (∫ x, a x) = 1)
    (hb : Continuous b) (v : L²) (n : ℕ) {Ω : ℝ} (hΩ : 0 ≤ Ω)
    (h : ∀ x y, ‖y-x‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖b y - b x‖ ≤ Ω) :
    MemLp (comm (kernel a n) b v) 2 volume ∧ lpNorm (comm (kernel a n) b v) 2 volume ≤ Ω * ‖v‖ := by
  have hh := comm_bound (kernel_smooth ha n).continuous (kernel_compact hs n) hb v hΩ
    (fun x y hy => h x y (by
      rw [norm_sub_rev]
      simpa using kernel_support hs n (subset_tsupport _ hy)))
  rwa [mass_norm hn hi, mul_one] at hh

/-- Above the smoothing frequency the residual uses Bernstein. The other
two terms use the differentiated kernel and coefficient, respectively. -/
theorem high {a b : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 1) (hn : ∀ x, 0 ≤ a x) (hi : (∫ x, a x) = 1)
    (hb : Continuous b) {u v : L²} {m : E} (hv : lineDerivOp m (ι₂ u) = ι₂ v)
    (n l : ℕ) {N L : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L)
    (h : ∀ x y, ‖y-x‖ ≤ (2 : ℝ)⁻¹ ^ n → ‖b y - b x‖ ≤ N)
    (h' : ∀ x y, ‖y-x‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b y - b x‖ ≤ L) :
    let D := ∫ z, ‖derivKernel a m z‖
    lpNorm (comm (kernel a n) b v) 2 volume ≤
      (L + L) * ‖v‖ + ((L + N + L) * (2 ^ n * D) * ‖u‖ + (2 ^ l * D * L) * ‖u‖) := by
  intro D
  obtain ⟨c, hc, he, hd⟩ := regularize ha hs hn hi hb l h'
  have hk := kernel_smooth ha n
  have ht := kernel_compact hs n
  have hr := comm_bound hk.continuous ht (hb.sub hc.continuous) v (add_nonneg hL hL)
    (fun x y _ => by
      simp only [Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_sub_rev]; exact he y)
        (by rw [norm_sub_rev]; exact he x)))
  rw [mass_norm hn hi, mul_one] at hr
  have hp := comm_bound (deriv_smooth hk m).continuous (ht.fderiv_apply ℝ m) hc.continuous u
    (add_nonneg (add_nonneg hL hN) hL) (fun x y hy => by
      have hh : ‖y-x‖ ≤ (2 : ℝ)⁻¹ ^ n := by
        rw [norm_sub_rev]
        simpa using kernel_support hs n ((tsupport_fderiv_apply_subset ℝ m)
          (subset_tsupport (derivKernel (kernel a n) m) hy))
      simpa only [norm_sub_rev (b x) (c x)] using
        (norm_sub_le_norm_sub_add_norm_sub (c y) (b x) (c x)).trans
          (add_le_add ((norm_sub_le_norm_sub_add_norm_sub (c y) (b y) (b x)).trans
            (add_le_add (he y) (h x y hh))) (show ‖b x - c x‖ ≤ L by rw [norm_sub_rev]; exact he x)))
  rw [deriv_mass ha] at hp
  have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  have hq := convolution_bound hk.continuous ht (deriv_smooth hc m).continuous u
    (show 0 ≤ 2 ^ l * D * L by positivity) (hd m)
  dsimp only at hq
  rw [mass_norm hn hi, mul_one] at hq
  have heq : comm (kernel a n) b v = comm (kernel a n) (b-c) v +
      (comm (derivKernel (kernel a n) m) c u -
        (kernel a n ⋆[mulℝ, volume] fun y => derivKernel c m y • u y)) := by
    conv_lhs => rw [← sub_add_cancel b c, comm_add hk.continuous ht (hb.sub hc.continuous) hc.continuous]
    exact congrArg (_ + ·) (funext (comm_parts hk ht hc hv))
  rw [heq]
  exact (lpNorm_add_le hr.1 (by norm_num)).trans (add_le_add hr.2
    ((lpNorm_sub_le hp.1 (by norm_num)).trans (add_le_add hp.2 hq.2)))

end

end SpontaneousStochasticity.Deductions.Commutator
