module

public import SpontaneousStochasticity.Stopped.Occupation
public import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Classical.Laplace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Inverting the occupation identities for smooth tests -/

public section

namespace SpontaneousStochasticity.Stopped

open Homogenization MarkovProcess MeasureTheory Set Filter
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

private theorem stopped_laplace_scalar (F : ℝ → ℝ) (hc : Continuous F)
    {b : ℝ} (hb : ∀ t, |F t| ≤ b)
    (h : ∀ n : ℕ+, ∫ r in Ici (0 : ℝ), Real.exp (-((n : ℕ) : ℝ) * r) * F r = 0) :
    ∀ t : ℝ, 0 ≤ t → F t = 0 := by
  let k : ℕ+ := 1
  let : Unique (Fin k) := inferInstanceAs (Unique (Fin 1))
  let e := MeasurableEquiv.funUnique (Fin k) ℝ
  have he (r : Fin k → ℝ) : e r = r default := rfl
  have hp : MeasurePreserving e volume volume := volume_preserving_piUnique _
  have hpre : e ⁻¹' Ici (0 : ℝ) = Ici 0 := by
    ext x
    change 0 ≤ e x ↔ ∀ i, 0 ≤ x i
    rw [he]
    exact ⟨fun hx i => Subsingleton.elim (default : Fin k) i ▸ hx, fun hx => hx default⟩
  have hzero := SpontaneousStochasticity.Classical.laplace_transform_uniqueness k
    (F ∘ e) (hc.comp (continuous_apply default)).continuousOn ⟨b, fun s _ => hb (e s)⟩
    (fun n => by
      have hh := hp.setIntegral_preimage_emb e.measurableEmbedding
        (fun r : ℝ => Real.exp (-((n default : ℕ) : ℝ) * r) * F r) (Ici 0)
      rw [hpre] at hh
      simpa only [Fintype.sum_unique, Function.comp_apply, he, neg_mul] using
        hh.trans (h (n default)))
  intro t ht
  exact hzero (x := fun _ => t) (fun _ => ht)

/-- Fubini expresses the mean occupation as the Laplace transform of the mean killed
observation. Finiteness of the path measure and a positive discount bound the product integral. -/
theorem integral_occupationIntegral_eq_laplace_stopped {Q : Set (Vec d)} (hQ : IsOpen Q)
    {lam : ℝ} (hlam : 0 < lam) {f : Vec d → ℝ} (hf : Measurable f)
    {b : ℝ} (hb : 0 ≤ b) (hfb : ∀ y, ‖f y‖ ≤ b)
    (μ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ] :
    (∫ w, Viscous.occupationIntegral Q lam f w ∂μ) =
      ∫ r in Ici (0 : ℝ), Real.exp (-lam * r) *
        ∫ w, stoppedObservation Q f r.toNNReal w ∂μ := by
  let timeMeasure : Measure ℝ := volume.restrict (Ici 0)
  let H (p : ℝ × ContinuousPath (Vec d)) :=
    Real.exp (-lam * p.1) * stoppedObservation Q f p.1.toNNReal p.2
  have hm : Measurable H :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      ((measurable_stoppedObservation_joint hQ hf).comp
        (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst)))
  have hi : Integrable H (timeMeasure.prod μ) := by
    have hmajor := ((integrableOn_stopped_discount_exp hlam).mul_const b).comp_fst μ
    refine hmajor.mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_stoppedObservation_le hb hfb _ _) (Real.exp_pos _).le
  simp_rw [occupationIntegral_eq_stoppedObservation]
  calc
    _ = ∫ p, H p ∂(timeMeasure.prod μ) := (integral_prod_symm H hi).symm
    _ = ∫ r in Ici (0 : ℝ), ∫ w, H (r, w) ∂μ := integral_prod H hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro r _
      exact integral_const_mul (Real.exp (-lam * r)) (fun w => stoppedObservation Q f r.toNNReal w)

private theorem stopped_mean_continuous {Q : Set (Vec d)} (hQ : IsOpen Q)
    (f : C(Vec d, ℝ)) (hf : ∀ y ∉ Q, f y = 0)
    {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ y, ‖f y‖ ≤ b)
    (μ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ] :
    Continuous (fun t : ℝ => ∫ w, stoppedObservation Q f t.toNNReal w ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun r => ((measurable_stoppedObservation_joint hQ f.continuous.measurable).comp
      (measurable_id.prodMk (measurable_const (a := r.toNNReal)))).aestronglyMeasurable)
    ⟨b, Eventually.of_forall fun r => ae_of_all _ (norm_stoppedObservation_le hb hbound r.toNNReal)⟩
    (ae_of_all _ fun w => ((continuous_stoppedObservation_time hQ f hf w).comp
      continuous_real_toNNReal).continuousAt)

/-- For finite path measures, identical occupations for all positive discounts and smooth
compact tests imply identical killed observations for each time and smooth test. -/
theorem stopped_smooth_observation_eq {Q : TopologicalSpace.Opens (Vec d)}
    (μ ν : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (lam : ℝ), 0 < lam → ∀ f : 𝓓(Q, ℝ),
      (∫ w, Viscous.occupationIntegral Q lam f w ∂μ) =
        ∫ w, Viscous.occupationIntegral Q lam f w ∂ν)
    (t : ℝ≥0) (f : 𝓓(Q, ℝ)) :
    (∫ w, stoppedObservation Q f t w ∂μ) = ∫ w, stoppedObservation Q f t w ∂ν := by
  let f' : C(Vec d, ℝ) := ⟨f, f.continuous⟩
  have hf0 : ∀ y ∉ (Q : Set (Vec d)), f' y = 0 := f.zero_on_compl
  obtain ⟨b, hb⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hb0 := (norm_nonneg (f 0)).trans (hb 0)
  let E (ρ : Measure (ContinuousPath (Vec d))) (r : ℝ) :=
    ∫ w, stoppedObservation Q f r.toNNReal w ∂ρ
  have hc (ρ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure ρ] : Continuous (E ρ) :=
    stopped_mean_continuous Q.isOpen f' hf0 hb0 hb ρ
  have hn (ρ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure ρ] (r : ℝ) :
      ‖E ρ r‖ ≤ b * ρ.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (norm_stoppedObservation_le hb0 hb r.toNNReal))
  have hi (ρ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure ρ] {lam : ℝ} (hlam : 0 < lam) :
      IntegrableOn (fun r : ℝ => Real.exp (-lam * r) * E ρ r) (Ici 0) := by
    refine ((integrableOn_stopped_discount_exp hlam).mul_const (b * ρ.real univ)).mono' ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
        |>.aestronglyMeasurable.mul (hc ρ).aestronglyMeasurable
    · exact ae_of_all _ fun r => by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hn ρ r) (Real.exp_pos _).le
  have hzero := stopped_laplace_scalar (fun r => E μ r - E ν r) ((hc μ).sub (hc ν))
    (b := b * μ.real univ + b * ν.real univ) (fun r => by
      rw [← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add (hn μ r) (hn ν r))) ?_
    (t : ℝ) NNReal.zero_le_coe
  · simpa only [E, Real.toNNReal_coe, sub_eq_zero] using hzero
  · intro n
    have hpos : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    simp_rw [mul_sub]
    rw [integral_sub (hi μ hpos) (hi ν hpos), sub_eq_zero,
      ← integral_occupationIntegral_eq_laplace_stopped Q.isOpen hpos f.continuous.measurable hb0 hb μ,
      ← integral_occupationIntegral_eq_laplace_stopped Q.isOpen hpos f.continuous.measurable hb0 hb ν]
    exact h _ hpos f

end

end SpontaneousStochasticity.Stopped
