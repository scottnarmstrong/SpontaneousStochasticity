module

public import SpontaneousStochasticity.BlockExpansion.Conditioning.Cancel
import SpontaneousStochasticity.BlockExpansion.Conditioning.Control
import SpontaneousStochasticity.BlockExpansion.Conditioning.Gradient
import SpontaneousStochasticity.BlockExpansion.Conditioning.Norm
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Energy of the averaged remainder -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP) {β : ℝ}

theorem included : b.Q 3 ⊆ b.Q 5 := cube_mono (by omega)

theorem energy_factor (j : ℤ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ g : Vec d → Vec d,
      energy b.ν b.s (b.Q j) g =
      c * eLpNorm (HilbertVec.ofVec ∘ g) 2 (volume.restrict (b.Q j)) := by
  let k := (volume (b.Q j))⁻¹
  have hk : k ≠ 0 := ENNReal.inv_ne_zero.mpr (cube_vol _).2
  have ht : k ≠ ∞ := ENNReal.inv_ne_top.mpr (cube_vol _).1
  have hs : 0 < b.s := (effectiveDiffusivity P hP b.m b.ν).property
  have hn := b.ν.property
  refine ⟨ENNReal.ofReal (Real.sqrt (b.ν / b.s)) * k ^ (1 / (2 : ℝ≥0∞)).toReal,
    mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (div_pos hn hs))).ne' ?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_, ?_⟩
  · exact (ENNReal.rpow_pos_of_nonneg (by positivity) ENNReal.toReal_nonneg).ne'
  · exact (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ht).ne
  · intro g
    unfold energy spatialL2
    rw [eLpNorm_smul_measure_of_ne_zero hk, smul_eq_mul, mul_assoc]

theorem rem_energy (β : ℝ) (ω : ShellSequence d) :
    energy b.ν b.s (b.Q 3) (b.remainderGrad ω) ≤
      b.Y β 3 b.remainder b.remainderGrad (b.load b.v) ω := le_self_add

theorem rem_prod (hy : MemLp (b.Y β 3 b.remainder b.remainderGrad (b.load b.v)) 2
    P.toMeasure) :
    MemLp (Function.uncurry b.remainderGrad) 2 (P.toMeasure.prod (volume.restrict (b.Q 3))) := by
  obtain ⟨c, hc, ht, hc'⟩ := energy_factor b 3
  have hm := (promote_meas (rem_grad_meas b)).aestronglyMeasurable
    (μ := P.toMeasure.prod (volume.restrict (b.Q 3)))
  have he := slice_norm hm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
  apply (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
    (f := Function.uncurry fun ω => HilbertVec.ofVec ∘ b.remainderGrad ω)
  apply memLp_iff.mpr
  rw [← he.2]
  refine lt_of_le_of_lt (scale_bound he.1 ?_)
    (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hc).lt_top hy.eLpNorm_lt_top)
  filter_upwards with ω
  rw [enorm_eq_self]
  have h := mul_le_mul_right (rem_energy b β ω) c⁻¹
  rw [hc', ← mul_assoc, ENNReal.inv_mul_cancel hc ht, one_mul] at h
  exact h

theorem promote_mean {g : ShellSequence d → Vec d → Vec d} {U : Set (Vec d)}
    [IsFiniteMeasure (volume.restrict U)]
    (hg : MemLp (Function.uncurry g) 2 (P.toMeasure.prod (volume.restrict U))) :
    HilbertVec.ofVec ∘ mean P.toMeasure g =ᵐ[volume.restrict U]
      mean P.toMeasure (fun η => HilbertVec.ofVec ∘ g η) := by
  filter_upwards [(hg.integrable (by norm_num)).prod_left_ae] with x hx
  exact ((HilbertVec.ofVecL d).integral_comp_comm hx).symm

/-- The energy of a mean gradient is bounded by the root mean square of the energies. -/
theorem mean_energy {g : ShellSequence d → Vec d → Vec d} {X : ShellSequence d → ℝ≥0∞}
    {v : Vec d → Vec d} (hm : Measurable (Function.uncurry g))
    (hg : MemLp (Function.uncurry g) 2 (P.toMeasure.prod (volume.restrict (b.Q 3))))
    (he : v =ᵐ[volume.restrict (b.Q 3)] mean P.toMeasure g)
    (hx : ∀ᵐ η ∂P.toMeasure, energy b.ν b.s (b.Q 3) (g η) ≤ X η) :
    energy b.ν b.s (b.Q 3) v ≤ eLpNorm X 2 P.toMeasure := by
  have : IsFiniteMeasure (volume.restrict (b.Q 3)) := isFiniteMeasure_restrict.mpr (cube_vol _).2
  obtain ⟨c, hc, ht, hc'⟩ := energy_factor b 3
  have h := (he.fun_comp HilbertVec.ofVec).trans (promote_mean hg)
  rw [hc', eLpNorm_congr_ae h]
  have hp := (promote_meas hm).stronglyMeasurable
  have hs := (slice_norm (μ := P.toMeasure) (ν := volume.restrict (b.Q 3))
    hp.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).1
  have hb : eLpNorm (fun η => eLpNorm (HilbertVec.ofVec ∘ g η) 2
      (volume.restrict (b.Q 3))) 2 P.toMeasure ≤ c⁻¹ * eLpNorm X 2 P.toMeasure := by
    refine scale_bound hs ?_
    filter_upwards [hx] with η hη
    have hh := mul_le_mul_right hη c⁻¹
    rw [hc', ← mul_assoc, ENNReal.inv_mul_cancel hc ht, one_mul] at hh
    rwa [enorm_eq_self]
  exact (mul_le_mul_right ((avg_norm hp).trans hb) c).trans_eq
    (by rw [← mul_assoc, ENNReal.mul_inv_cancel hc ht, one_mul])

/-- The averaged remainder and the averaged difference have the same weak gradient
because their potentials agree throughout the smaller cube. -/
theorem rem_grad_identity
    (hw : Regular P (b.Q 5) b.w) (hq : NewSlope b)
    (hr : Regular P (b.Q 3) b.remainder)
    (hd : MemLp (Function.uncurry b.remainderGrad) 2
      (P.toMeasure.prod (volume.restrict (b.Q 3))))
    (sw : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω))
    (sr : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.remainder ω)
      (b.remainderGrad ω) (b.load b.v ω)) :
    ∀ᵐ ω ∂P.toMeasure, bar P b.m b.dw ω =ᵐ[volume.restrict (b.Q 3)]
      bar P b.m b.remainderGrad ω := by
  have : IsFiniteMeasure (volume.restrict (b.Q 3)) := isFiniteMeasure_restrict.mpr (cube_vol _).2
  have hw3 : Regular P (b.Q 3) b.w := by
    have hc := (w_cont b).mono fun _ h => h.1.continuousOn (s := closure (b.Q 3))
    refine ⟨w_meas b, hc, memLp_iff.mpr (lt_of_le_of_lt (eLpNorm_mono_enorm_ae
      (supN_meas (section_meas (w_meas b)) hc).aestronglyMeasurable ?_) hw.bound.eLpNorm_lt_top)⟩
    filter_upwards with ω
    rw [enorm_eq_self, enorm_eq_self]
    exact iSup_le fun x => iSup_le fun hx => le_iSup_of_le x
      (le_iSup_of_le (closure_mono (included b) hx) le_rfl)
  filter_upwards [join_prod hP b.m (rem_grad_meas b) hd, join_prod hP b.m (rem_meas b) hr.product,
    join_prod hP b.m (dw_meas b) (dw_prod b (U := b.Q 3)),
    join_prod hP b.m (w_meas b) hw3.product, join_ae hP b.m sw, join_ae hP b.m sr,
    cancel_frozen b hw hq] with ω hD hR hG hW s t eq
  have ho : IsOpen (b.Q 3) := cube_open _
  exact unique_grad ho ((ae_restrict_mem ho.measurableSet).mono fun x hx =>
    eq x (subset_closure (included b hx)))
    (mean_weak (cube_compact _) hW hG (s.mono fun _ h =>
      (solves_weak h).restrict ho (included b)))
    (mean_weak (cube_compact _) hR hD (t.mono fun _ h =>
      (solves_weak h).restrict ho (included b)))
    (mean_mem (fiber_meas (dw_meas b) _ _).stronglyMeasurable hG)
    (mean_mem (fiber_meas (rem_grad_meas b) _ _).stronglyMeasurable hD)

end SpontaneousStochasticity.BlockExpansion.Conditioning
