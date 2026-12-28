module

public import SpontaneousStochasticity.Sharp.Green.Curves
import SpontaneousStochasticity.Sharp.Green.Moving
import SpontaneousStochasticity.Sharp.Green.Occupation
import SpontaneousStochasticity.Invariance.CubeDuality
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Extension of killed duality to continuous data vanishing on the exterior. -/

open Homogenization MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

namespace SpontaneousStochasticity.Sharp.Green
open Viscous Invariance
public section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z : Vec d} {l : ℝ}

theorem finite_cube (z : Vec d) (l : ℝ) : IsFiniteMeasure (volume.restrict (openCube z l)) :=
  (viscousCube_domain z l).isFiniteMeasure_restrict_volume

theorem cube_size (z : Vec d) (hl : 0 < l) : volume.real (openCube z l) = l ^ d := by
  rw [Measure.real, Classical.volume_openCube_side z hl, ENNReal.toReal_ofReal (by positivity)]

theorem killed_meas (hL : IsViscousPathFamily hg j ν L) (hQ : IsOpen Q)
    (t : ℝ) (f : Space d) : Measurable (killed Q L t f) := by
  obtain ⟨K,hK⟩ := hL.1
  exact (measurable_dissipation_path_transition L hK.1 ⟨Q,hQ⟩ f).comp
    ((measurable_const (a := t.toNNReal)).prodMk measurable_id)

theorem killed_norm (Q : Set (Vec d)) (L : Vec d → PathLaw d)
    (t : ℝ) (f : Space d) (x : Vec d) : ‖killed Q L t f x‖ ≤ ‖f‖ :=
  killed_bound (norm_nonneg f) (fun y _ => f.norm_coe_le_norm y) t x

theorem integrable_pair [IsFiniteMeasure (volume.restrict Q)]
    (hL : IsViscousPathFamily hg j ν L) (hQ : IsOpen Q)
    (t : ℝ) (f g : Space d) :
    IntegrableOn (fun x => g x * killed Q L t f x) Q := by
  refine Integrable.of_bound (g.continuous.measurable.mul
    (killed_meas hL hQ t f)).aestronglyMeasurable (‖g‖ * ‖f‖) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul (g.norm_coe_le_norm x) (killed_norm Q L t f x) (norm_nonneg _) (norm_nonneg _)

/-- Thresholding the values gives uniform approximation by functions whose
closed support lies inside the open set. -/
theorem closure_tests (f : Space d) (hf : ∀ x ∉ Q, f x = 0) :
    f ∈ closure {u : Space d | tsupport u ⊆ Q} := by
  rw [Metric.mem_closure_iff]
  intro ε he
  let a := ε/2
  have ha : 0 < a := half_pos he
  let v (x : Vec d) := f x - max (-a) (min a (f x))
  have hv (x) : |f x - v x| ≤ a := by
    rw [show f x - v x = max (-a) (min a (f x)) by unfold v; ring]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hb (x) : ‖v x‖ ≤ ‖f‖ + a := by
    have := norm_sub_le (f x) (f x - v x)
    rw [sub_sub_cancel] at this
    exact this.trans (add_le_add (f.norm_coe_le_norm x) (hv x))
  let u : Space d := BoundedContinuousFunction.ofNormedAddCommGroup v
    (f.continuous.sub (continuous_const.max (continuous_const.min f.continuous))) _ hb
  refine ⟨u, ?_, lt_of_le_of_lt ?_ (half_lt_self he)⟩
  · have hs : Function.support u ⊆ {x | a ≤ |f x|} := by
      intro x hx
      change a ≤ |f x|
      by_contra h
      have hh := abs_lt.mp (lt_of_not_ge h)
      apply hx
      change v x = 0
      unfold v
      rw [min_eq_right hh.2.le, max_eq_right hh.1.le, sub_self]
    have hc := closure_minimal hs (isClosed_le continuous_const f.continuous.abs)
    intro x hx
    by_contra ho
    have hh : a ≤ |f x| := hc hx
    rw [hf x ho, abs_zero] at hh
    exact ha.not_ge hh
  · apply (BoundedContinuousFunction.dist_le ha.le).mpr
    intro x
    rw [Real.dist_eq]
    exact hv x

private theorem integral_cont [IsFiniteMeasure (volume.restrict Q)]
    {H : Space d → Vec d → ℝ} (hm : ∀ f, Measurable (H f))
    (hc : ∀ x, Continuous (fun f => H f x)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f x, ‖H f x‖ ≤ C * ‖f‖) :
    Continuous (fun f => ∫ x in Q, H f x) := by
  rw [continuous_iff_continuousAt]
  intro f
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * (‖f‖ + 1))
    (Eventually.of_forall fun g => (hm g).aestronglyMeasurable) ?_ (integrable_const _)
    (ae_of_all _ fun x => (hc x).continuousAt)
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (lt_add_one ‖f‖))] with g hg
  exact ae_of_all _ fun x => (hb g x).trans (mul_le_mul_of_nonneg_left hg.le hC)

/-- Reversing the stream gives the adjoint transition even when the forward
test has support meeting the boundary. -/
theorem duality (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : Ioi (0 : ℝ)) (hl : 0 < l) (t : ℝ) (f g : Space d)
    (hf : ∀ x ∉ openCube z l, f x = 0) (hg' : tsupport g ⊆ openCube z l) :
    let Q := openCube z l
    let L := livePathLawFor hd hg j ν
    let R := livePathLawFor hd hg (Gauge.negateOmegaReg j) ν
    (∫ x in Q, g x * killed Q L t f x) = ∫ x in Q, f x * killed Q R t g x := by
  let Q := openCube z l
  let L := livePathLawFor hd hg j ν
  let R := livePathLawFor hd hg (Gauge.negateOmegaReg j) ν
  have hL := livePathLawFor_isViscousPathFamily hd hg j ν
  have hR := livePathLawFor_isViscousPathFamily hd hg (Gauge.negateOmegaReg j) ν
  have hQ := (viscousCube_domain z l).1
  let := finite_cube z l
  have c1 : Continuous (fun u : Space d => ∫ x in Q, g x * killed Q L t u x) := by
    refine integral_cont (fun u => g.continuous.measurable.mul (killed_meas hL hQ t u))
      (fun x => ?_) (norm_nonneg g) fun u x => ?_
    · have h := (trans hQ L x t).continuous
      have hh : Continuous (fun u : Space d => trans hQ L x t u) := h
      simp only [trans_eq] at hh
      exact continuous_const.mul hh
    · rw [norm_mul]
      exact mul_le_mul (g.norm_coe_le_norm x) (killed_norm Q L t u x) (norm_nonneg _) (norm_nonneg _)
  have c2 : Continuous (fun u : Space d => ∫ x in Q, u x * killed Q R t g x) := by
    refine integral_cont (fun u => u.continuous.measurable.mul (killed_meas hR hQ t g))
      (fun x => (continuous_id.eval continuous_const).mul continuous_const)
      (norm_nonneg g) fun u x => ?_
    rw [norm_mul, mul_comm ‖g‖]
    exact mul_le_mul (u.norm_coe_le_norm x) (killed_norm Q R t g x) (norm_nonneg _) (norm_nonneg _)
  refine closure_minimal ?_ (isClosed_eq c1 c2) (closure_tests f hf)
  intro u hu
  exact diss_killed_cube_duality hd hg j ν z hl t.toNNReal u g hu hg'

end
end SpontaneousStochasticity.Sharp.Green
