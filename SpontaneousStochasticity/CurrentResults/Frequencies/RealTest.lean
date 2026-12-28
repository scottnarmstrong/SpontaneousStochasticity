module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.FourierTransform

/-! # Real tests obtained by even Fourier multipliers -/

public section

namespace SpontaneousStochasticity.CurrentResults.Frequencies

open Homogenization MeasureTheory FourierTransform Yaglom
open scoped ENNReal SchwartzMap ComplexConjugate

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => Lp ℂ 2 (volume : Measure E)

private theorem fourier_conj (f : E → ℂ) (x : E) :
    𝓕 (conj ∘ f) x = conj (𝓕 f (-x)) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  congr 2
  push_cast
  ring

private theorem fourier_conj_ae (u : H) :
    ∀ᵐ x ∂(volume : Measure E),
      𝓕 (Complex.conjCLE.toContinuousLinearMap.compLp u) x = conj (𝓕 u (-x)) := by
  let L := Complex.conjCLE.toContinuousLinearMap
  let C : H →L[ℝ] H := L.compLpL 2 volume
  let m := Measure.measurePreserving_neg (volume : Measure E)
  let R : H →ₗᵢ[ℂ] H := Lp.compMeasurePreservingₗᵢ ℂ Neg.neg m
  have href (v : H) : ∀ᵐ x ∂(volume : Measure E), C (R v) x = conj (v (-x)) := by
    filter_upwards [L.coeFn_compLp (R v), Lp.coeFn_compMeasurePreserving v m] with x hx hy
    exact hx.trans (congrArg L hy)
  have heq : 𝓕 (C u) = C (R (𝓕 u)) := by
    refine DenseRange.induction_on (p := fun v : H => 𝓕 (C v) = C (R (𝓕 v)))
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u ?_ ?_
    · exact isClosed_eq (continuous_fourier.comp C.continuous)
        (C.continuous.comp (R.continuous.comp continuous_fourier))
    · intro f
      change 𝓕 (C (f.toLp 2)) = C (R (𝓕 (f.toLp 2)))
      have hc : C (f.toLp 2) = (f.postcompCLM L).toLp 2 := by
        apply Lp.ext
        filter_upwards [L.coeFn_compLp (f.toLp 2), f.coeFn_toLp 2,
          (f.postcompCLM L).coeFn_toLp 2] with x hx hy hz
        exact hx.trans ((congrArg L hy).trans hz.symm)
      rw [hc, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
      apply Lp.ext
      filter_upwards [(𝓕 (f.postcompCLM L)).coeFn_toLp 2, href ((𝓕 f).toLp 2),
        m.quasiMeasurePreserving.ae_eq_comp ((𝓕 f).coeFn_toLp 2)] with x hx hy hz
      change ((𝓕 f).toLp 2 volume) (-x) = (𝓕 f) (-x) at hz
      rw [hx, hy, hz,
        SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      exact fourier_conj f x
  change ∀ᵐ x ∂(volume : Measure E), 𝓕 (C u) x = _
  rw [heq]
  exact href _

private theorem real_multiplier {u w : H} {f : Vec d → ℝ}
    (hu : ∀ᵐ x ∂(volume : Measure E), u x = Complex.ofReal (f (WithLp.ofLp x)))
    (a : E → ℝ) (ha : ∀ x, a (-x) = a x)
    (hw : ∀ᵐ x ∂(volume : Measure E), 𝓕 w x = Complex.ofReal (a x) * 𝓕 u x) :
    ∀ᵐ x ∂(volume : Measure E), w x = Complex.ofReal (w x).re := by
  let L := Complex.conjCLE.toContinuousLinearMap
  have hcu : L.compLp u = u := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLp u, hu] with x hx hy
    rw [hx, hy]
    exact Complex.conj_ofReal _
  have hcw : L.compLp w = w := by
    apply (Lp.fourierTransformₗᵢ E ℂ).injective
    apply Lp.ext
    have hu' := fourier_conj_ae u
    rw [hcu] at hu'
    filter_upwards [fourier_conj_ae w, hw, hu',
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp hw]
      with x hx hy hz hn
    change 𝓕 w (-x) = Complex.ofReal (a (-x)) * 𝓕 u (-x) at hn
    exact hx.trans (by rw [hn, ha, map_mul, Complex.conj_ofReal, ← hz]; exact hy.symm)
  have hw' := L.coeFn_compLp w
  rw [hcw] at hw'
  filter_upwards [hw'] with x hx
  exact (Complex.conj_eq_iff_re.mp hx.symm).symm

/-- An even real multiplier gives a real whole-space test with the same L² norm. -/
theorem exists_real_test {u w : H} {f : Vec d → ℝ}
    (hu : ∀ᵐ x ∂(volume : Measure E), u x = Complex.ofReal (f (WithLp.ofLp x)))
    (a : E → ℝ) (ha : ∀ x, a (-x) = a x)
    (hw : ∀ᵐ x ∂(volume : Measure E), 𝓕 w x = Complex.ofReal (a x) * 𝓕 u x) :
    ∃ g : WholeL2 d, (∀ᵐ x ∂(volume : Measure E), w x = Complex.ofReal (g (WithLp.ofLp x))) ∧
      ‖g‖ = ‖w‖ ∧ (∫ x, g x * f x) = inner ℝ w u := by
  let G : Vec d → ℝ := fun x => (w (WithLp.toLp 2 x)).re
  have hG : MemLp G 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    exact ((Lp.memLp w).continuousLinearMap_comp Complex.reCLM).comp_measurePreserving
      (PiLp.volume_preserving_toLp _)
  let g : WholeL2 d := hG.toLp G
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hg : (⇑g) =ᵐ[volume] G := by
    have h : (⇑g) =ᵐ[volume.restrict Set.univ] G := hG.coeFn_toLp
    simpa only [Measure.restrict_univ] using h
  have hr : ∀ᵐ x ∂(volume : Measure E), w x = Complex.ofReal (g (WithLp.ofLp x)) := by
    filter_upwards [real_multiplier hu a ha hw, he.quasiMeasurePreserving.ae_eq_comp hg]
      with x hx hy
    exact hx.trans (congrArg Complex.ofReal hy.symm)
  refine ⟨g, hr, ?_, ?_⟩
  · have hm : MemLp (⇑g) 2 volume := by
      simpa only [Measure.restrict_univ] using Lp.memLp g
    simp only [Lp.norm_def, Measure.restrict_univ]
    rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable he]
    congr 1
    apply eLpNorm_congr_norm_ae (hm.comp_measurePreserving he).aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
    filter_upwards [hr] with x hx
    rw [hx, Complex.norm_real]
    rfl
  · rw [← he.integral_comp' (fun x => g x * f x), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr, hu] with x hx hy
    rw [hx, hy, real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul, mul_comm (f _)]
    rfl

end SpontaneousStochasticity.CurrentResults.Frequencies
