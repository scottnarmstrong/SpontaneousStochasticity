module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.BlockExpansion.Conditioning.Norm

/-! # Weak equations averaged at a fixed lower coefficient -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Algsuperdiff.Section4.Support
open scoped Matrix.Norms.Elementwise

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
  {U : Set (Vec d)} [IsFiniteMeasure (volume.restrict U)]
  {u : A → Vec d → ℝ} {g F : A → Vec d → Vec d} {a : CoeffField d}

@[expose] noncomputable def mean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure A) (f : A → Vec d → V) (x : Vec d) := ∫ z, f z x ∂μ

omit [IsFiniteMeasure (volume.restrict U)] in
theorem mean_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : A → Vec d → V} (hm : StronglyMeasurable (Function.uncurry f))
    (hf : MemLp (Function.uncurry f) 2 (μ.prod (volume.restrict U))) :
    MemLp (mean μ f) 2 (volume.restrict U) := by
  apply memLp_iff.mpr
  exact (avg_norm hm).trans_lt ((slice_norm hf.aestronglyMeasurable
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).2.trans_lt hf.eLpNorm_lt_top)

theorem test_mem (hK : IsCompact (closure U)) {t : Vec d → ℝ} (ht : Continuous t)
    (p : ℝ≥0∞) : MemLp t p (volume.restrict U) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ht.continuousOn
  exact MemLp.of_bound ht.aestronglyMeasurable C
    ((ae_restrict_of_forall_mem (μ := volume) (s := closure U) isClosed_closure.measurableSet
      hC).filter_mono (ae_mono (Measure.restrict_mono subset_closure le_rfl)))

omit [IsFiniteMeasure (volume.restrict U)] in
private theorem scalar_test {t : Vec d → ℝ} (ht : MemL2On U t)
    (hu : MemLp (Function.uncurry u) 2 (μ.prod (volume.restrict U))) :
    (∫ x in U, mean μ u x * t x) = ∫ z, ∫ x in U, u z x * t x ∂volume ∂μ := by
  have hi : Integrable (Function.uncurry fun z x => u z x * t x) (μ.prod (volume.restrict U)) :=
    hu.integrable_mul (ht.comp_snd μ)
  rw [integral_integral_swap hi]
  simp only [mean, integral_mul_const]

private theorem mean_coord (hg : MemLp (Function.uncurry g) 2 (μ.prod (volume.restrict U)))
    (i : Fin d) :
    (fun x => mean μ g x i) =ᵐ[volume.restrict U] mean μ (fun z x => g z x i) := by
  filter_upwards [(hg.integrable (by norm_num)).prod_left_ae] with x hx
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm hx).symm

theorem component {B : Type*} [MeasurableSpace B] {ν : Measure B} {f : B → Vec d}
    {p : ℝ≥0∞} (h : MemLp f p ν) (i : Fin d) : MemLp (fun b => f b i) p ν :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp' h

/-- Averaging a square-integrable family of weak gradients differentiates the average. -/
theorem mean_weak (hK : IsCompact (closure U))
    (hu : MemLp (Function.uncurry u) 2 (μ.prod (volume.restrict U)))
    (hg : MemLp (Function.uncurry g) 2 (μ.prod (volume.restrict U)))
    (hw : ∀ᵐ z ∂μ, HasWeakGradientOn U (u z) (g z)) :
    HasWeakGradientOn U (mean μ u) (mean μ g) := by
  intro i φ hφ hc hs
  have ht := test_mem hK (hφ.continuous_fderiv (by simp) |>.clm_apply
    (continuous_const (y := basisVec i))) 2
  rw [scalar_test ht hu]
  have e : (∫ x in U, mean μ g x i * φ x) =
      ∫ z, ∫ x in U, g z x i * φ x ∂volume ∂μ := by
    refine Eq.trans ?_ (scalar_test (u := fun z x => g z x i)
      (test_mem hK hφ.continuous 2) (component hg i))
    exact integral_congr_ae ((mean_coord hg i).mono fun _ h => congrArg (· * _) h)
  rw [e, ← integral_neg]
  exact integral_congr_ae (hw.mono fun _ h => h i φ hφ hc hs)

private theorem dot_test {t : Vec d → Vec d} (ht : GradMemL2On U t)
    (hg : MemLp (Function.uncurry g) 2 (μ.prod (volume.restrict U))) :
    (∫ x in U, vecDot (mean μ g x) (t x)) = ∫ z, ∫ x in U, vecDot (g z x) (t x) ∂volume ∂μ := by
  have hi : Integrable (Function.uncurry fun z x => vecDot (g z x) (t x))
      (μ.prod (volume.restrict U)) := by
    simp only [vecDot]
    exact integrable_finsetSum _ fun i _ => (component hg i).integrable_mul ((ht i).comp_snd μ)
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [(hg.integrable (by norm_num)).prod_left_ae,
    ae_all_iff.mpr (mean_coord hg)] with x hx he
  unfold vecDot
  rw [integral_finsetSum (f := fun i z => g z x i * t x i) _ (fun i _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integrable_comp hx).mul_const
      (t x i))]
  exact Finset.sum_congr rfl fun i _ => by rw [he i, mean, integral_mul_const]

private theorem switch (M : Mat d) (v w : Vec d) :
    vecDot (matVecMul M v) w = vecDot v (matVecMul M.transpose w) := by
  simp only [vecDot, matVecMul, Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [IsFiniteMeasure (volume.restrict U)] in
theorem solves_weak {v : Vec d → ℝ} {D L : Vec d → Vec d}
    (h : Solves a U v D L) : HasWeakGradientOn U v D := by
  obtain ⟨w, hv, hd, _⟩ := h
  intro i φ hφ hc hs
  refine Eq.trans (integral_congr_ae (hv.symm.mono fun _ e => congrArg (· * _) e)) ?_
  refine (w.hasWeakGradient i φ hφ hc hs).trans (congrArg Neg.neg (integral_congr_ae ?_))
  exact hd.mono fun _ e => by simp only [e]

/-- At fixed old shells the coefficient can be included in the spatial test.
The same event then works for all zero-trace tests. -/
theorem mean_solves (hK : IsCompact (closure U)) (ha : Continuous a)
    (mu : StronglyMeasurable (Function.uncurry u))
    (mg : StronglyMeasurable (Function.uncurry g))
    (hu : MemLp (Function.uncurry u) 2 (μ.prod (volume.restrict U)))
    (hg : MemLp (Function.uncurry g) 2 (μ.prod (volume.restrict U)))
    (hF : MemLp (Function.uncurry F) 2 (μ.prod (volume.restrict U)))
    (hw : ∀ᵐ z ∂μ, Solves a U (u z) (g z) (F z)) :
    Solves a U (mean μ u) (mean μ g) (mean μ F) := by
  have hweak := hw.mono fun _ h => solves_weak h
  refine ⟨⟨mean μ u, mean μ g, mean_mem mu hu, component (mean_mem mg hg),
    mean_weak hK hu hg hweak⟩, Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl, ?_⟩
  intro φ
  let t := φ.toH1Function.grad
  have ht := φ.toH1Function.gradMemL2
  have hat : GradMemL2On U (fun x => matVecMul (a x).transpose (t x)) := by
    intro i
    simp only [matVecMul, Matrix.transpose_apply]
    exact memLp_finsetSum _ fun j _ =>
      (test_mem hK (show Continuous (fun x => a x j i) from (continuous_apply i |>.comp ((continuous_apply j).comp ha))) ∞).fun_mul (ht j)
  change (∫ x in U, vecDot (matVecMul (a x) (mean μ g x)) (t x)) = _
  simp_rw [switch]
  rw [dot_test hat hg, dot_test ht hF, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hw] with z hz
  obtain ⟨v, _, hd, he⟩ := hz
  refine Eq.trans (integral_congr_ae ?_) (he φ)
  filter_upwards [hd] with x hx
  simp only [hx, switch, t]

theorem unique_grad {v w : Vec d → ℝ} {D G : Vec d → Vec d} (hU : IsOpen U)
    (he : v =ᵐ[volume.restrict U] w)
    (hv : HasWeakGradientOn U v D) (hw : HasWeakGradientOn U w G)
    (hd : MemLp D 2 (volume.restrict U)) (hg : MemLp G 2 (volume.restrict U)) :
    D =ᵐ[volume.restrict U] G := by
  have hall (i : Fin d) : (fun x => D x i) =ᵐ[volume.restrict U] (fun x => G x i) := by
    refine HasWeakPartialDerivOn.ae_eq hU
      (IntegrableOn.locallyIntegrableOn ((component hd i).integrable (by norm_num)))
      (IntegrableOn.locallyIntegrableOn ((component hg i).integrable (by norm_num)))
      (hv i) ?_
    intro φ hφ hc hs
    exact (integral_congr_ae (he.mono fun _ h => congrArg (· * _) h)).trans (hw i φ hφ hc hs)
  filter_upwards [ae_all_iff.mpr hall] with x hx
  exact funext hx

end SpontaneousStochasticity.BlockExpansion.Conditioning
