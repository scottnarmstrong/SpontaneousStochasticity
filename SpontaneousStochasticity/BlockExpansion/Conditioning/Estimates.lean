module

public import SpontaneousStochasticity.BlockExpansion.Conditioning.Control
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Cancel
import SpontaneousStochasticity.BlockExpansion.Conditioning.Energy
import SpontaneousStochasticity.BlockExpansion.Conditioning.Load
import SpontaneousStochasticity.BlockExpansion.Conditioning.Norm
import SpontaneousStochasticity.BlockExpansion.Conditioning.Gradient

/-! # Conditional estimates for the energy and Hölder seminorms -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP) {β : ℝ} {g : ShellSequence d → Vec d → Vec d}

/-- The potential, gradient and uniform load norm are jointly square integrable. -/
theorem square_bound (hw : Regular P (b.Q 5) b.w)
    (hF : MemLp (fun ω => supN (b.Q 5) (HilbertVec.ofVec ∘ b.load b.v ω)) 2 P.toMeasure) :
    eLpNorm (fun ω => spatialL2 (b.Q 5) (b.w ω) +
      spatialL2 (b.Q 5) (HilbertVec.ofVec ∘ b.dw ω) +
      (⨆ x ∈ closure (b.Q 5), ‖HilbertVec.ofVec (b.load b.v ω x)‖ₑ)) 2 P.toMeasure < ∞ := by
  have ht : volume (b.Q 5) ≠ ∞ := (cube_vol _).2
  have : IsFiniteMeasure (volume.restrict (b.Q 5)) := isFiniteMeasure_restrict.mpr ht
  have hu := spatial_mem ht hw.product
  have hd := spatial_mem (f := fun ω => HilbertVec.ofVec ∘ b.dw ω) ht
    ((HilbertVec.ofVecL d).comp_memLp' (dw_prod b))
  exact ((hu.add hd).add hF).eLpNorm_lt_top

theorem pair_gradient_meas {w F} (h : b.MeanPair w g F) :
    Measurable (Function.uncurry g) := by
  obtain ⟨G, _, rfl⟩ := h.2.2.2.2
  exact (HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (Grad.measurable_shellRealization (Lp.stronglyMeasurable G).measurable)

theorem conditional_energy (mg : Measurable (Function.uncurry g))
    (hd : MemLp (Function.uncurry b.remainderGrad) 2
      (P.toMeasure.prod (volume.restrict (b.Q 3))))
    (he : ∀ᵐ ω ∂P.toMeasure, g ω =ᵐ[volume.restrict (b.Q 3)] bar P b.m b.remainderGrad ω)
    (hy : MemLp (b.Y β 3 b.remainder b.remainderGrad (b.load b.v)) 8 P.toMeasure) :
    eLpNorm (fun ω => energy b.ν b.s (b.Q 3) (g ω)) 8 P.toMeasure ≤
      eLpNorm (b.Y β 3 b.remainder b.remainderGrad (b.load b.v)) 8 P.toMeasure := by
  have hm := (slice_spatial (P := P) (b.Q 3) (promote_meas mg)).aemeasurable
  refine conditional_bound hP b.m (by norm_num) (by norm_num) hy.aestronglyMeasurable
    (aemeasurable_const.mul hm).aestronglyMeasurable ?_
  filter_upwards [he, join_prod hP b.m (rem_grad_meas b) hd] with ω hω h
  exact mean_energy b (fiber_meas (rem_grad_meas b) _ _) h hω
    (Filter.Eventually.of_forall fun _ => rem_energy b β _)

theorem conditional_holder (hw : Regular P (b.Q 5) b.w) (hq : NewSlope b)
    (hr : Regular P (b.Q 3) b.remainder)
    (hy : MemLp (b.Y β 3 b.remainder b.remainderGrad (b.load b.v)) 8 P.toMeasure) :
    eLpNorm (fun ω => potWeight b.m β *
      pairingHolderSeminormOn (b.Q 3) (1 - β) (bar P b.m b.w ω)) 8 P.toMeasure ≤
      eLpNorm (b.Y β 3 b.remainder b.remainderGrad (b.load b.v)) 8 P.toMeasure := by
  have hm := holder_meas (1 - β) (section_meas (bar_meas hw.joint b.m))
    ((hw.on_fibers hP b.m).mono fun _ h => h.1.mono ((included b).trans subset_closure))
  refine conditional_bound hP b.m (by norm_num) (by norm_num) hy.aestronglyMeasurable
    (aemeasurable_const.mul hm).aestronglyMeasurable ?_
  filter_upwards [cancel_frozen b hw hq, hr.on_fibers hP b.m] with ω he hi
  have heq : pairingHolderSeminormOn (b.Q 3) (1 - β) (bar P b.m b.w ω) =
      pairingHolderSeminormOn (b.Q 3) (1 - β) (bar P b.m b.remainder ω) := by
    unfold pairingHolderSeminormOn
    exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy =>
      iSup_congr fun _ => by rw [he x (subset_closure (included b hx)),
        he y (subset_closure (included b hy))]
  rw [heq]
  exact holder_mean (f := fun η => b.remainder (joinAt b.m ω η)) (by positivity)
    (fun x hx => (hi.2 x (subset_closure hx)).integrable (by norm_num))
    (Filter.Eventually.of_forall fun _ => pot_le b _)

/-- The conditional potential inherits the eighth moment bound of the remainder. -/
theorem crude (ha : 0 < 1 - β) (hw : Regular P (b.Q 5) b.w) (hq : NewSlope b)
    (mg : Measurable (Function.uncurry g))
    (he : ∀ᵐ ω ∂P.toMeasure, g ω =ᵐ[volume] bar P b.m b.dw ω)
    (sw : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω))
    (sr : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.remainder ω)
      (b.remainderGrad ω) (b.load b.v ω))
    (hy : MemLp (b.Y β 3 b.remainder b.remainderGrad (b.load b.v)) 8 P.toMeasure) :
    eLpNorm (b.Y β 3 (bar P b.m b.w) g 0) 8 P.toMeasure ≤
      2 * eLpNorm (b.Y β 3 b.remainder b.remainderGrad (b.load b.v)) 8 P.toMeasure := by
  have ht := hy.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 8)
  have hr := regular_Y b ha (rem_meas b) (rem_cont b) ht
  have hd := rem_prod b ht
  have hc := rem_grad_identity b hw hq hr hd sw sr
  have hE := conditional_energy b mg hd ((he.and hc).mono fun _ h =>
    h.1.restrict.trans h.2) hy
  have hH := conditional_holder b hw hq hr hy
  have eq : b.Y β 3 (bar P b.m b.w) g 0 =
      (fun ω => energy b.ν b.s (b.Q 3) (g ω)) +
        (fun ω => potWeight b.m β *
          pairingHolderSeminormOn (b.Q 3) (1 - β) (bar P b.m b.w ω)) := by
    funext ω
    have hz : pairingHolderSeminormOn (b.Q 3) (1 - β)
        (HilbertVec.ofVec ∘ (0 : Vec d → Vec d)) = 0 := by
      simp [pairingHolderSeminormOn]
    simp only [Expansion.Y, localSize, holderPairNorm, Pi.zero_apply, hz, mul_zero,
      add_zero, potWeight, Pi.add_apply]
  rw [eq, two_mul]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hE hH)

/-- The load of the mean is controlled by the product with the difference
potential, after cancellation of the contribution of the old potential. -/
theorem conditional_load (β : ℝ)
    (hv : Regular P (b.Q 5) (b.load b.v)) (hu : Regular P (b.Q 5) (b.load b.u)) :
    eLpNorm (fun ω => loadSize b.m β b.s (b.Q 3) (bar P b.m (b.load b.v) ω)) 12 P.toMeasure ≤
      eLpNorm (fun ω => loadSize b.m β b.s (b.Q 3) (b.load b.w ω)) 12 P.toMeasure := by
  have h1 := hv.on_fibers hP b.m
  have h2 := hu.on_fibers hP b.m
  refine conditional_bound hP b.m (by norm_num) (by norm_num)
    (loadSize_meas _ _ _ _ (load_meas b (w_meas b))
      ((w_cont b).mono fun _ h => (load_cont b h.1).continuousOn))
    (loadSize_meas _ _ _ _ (bar_meas hv.joint _)
      (h1.mono fun _ h => h.1.mono ((included b).trans subset_closure))) ?_
  filter_upwards [h1, h2, cancel_old b hv hu] with ω hv' hu' he
  let f := fun η x => b.load b.w (joinAt b.m ω η) x
  have hi (x) (hx : x ∈ b.Q 3) : Integrable (fun η => f η x) P.toMeasure := by
    have h := subset_closure (included b hx)
    simp only [f, load_sub]
    exact ((hv'.2 x h).integrable (by norm_num)).sub ((hu'.2 x h).integrable (by norm_num))
  have eq (x) (hx : x ∈ b.Q 3) : HilbertVec.ofVec (bar P b.m (b.load b.v) ω x) =
      ∫ η, HilbertVec.ofVec (f η x) ∂P.toMeasure := by
    rw [he x (subset_closure (included b hx))]
    exact ((HilbertVec.ofVecL d).integral_comp_comm (hi x hx)).symm
  have hs : 0 < b.s := (effectiveDiffusivity P hP b.m b.ν).property
  have ht := holder_mean (f := fun η => HilbertVec.ofVec ∘ f η)
    (U := b.Q 3) (α := 1 - β) (c := b.s⁻¹ * (3 : ℝ) ^ ((1 - β) * (b.m : ℝ)))
    (μ := P.toMeasure) (by positivity)
    (fun x hx => (HilbertVec.ofVecL d).integrable_comp (hi x hx))
    (X := fun η => loadSize b.m β b.s (b.Q 3) (f η))
    (Filter.Eventually.of_forall fun _ => le_rfl)
  refine le_trans (le_of_eq ?_) ht
  unfold loadSize pairingHolderSeminormOn
  congr 1
  exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy =>
    iSup_congr fun _ => by simp only [Function.comp_apply, eq x hx, eq y hy]

end SpontaneousStochasticity.BlockExpansion.Conditioning
