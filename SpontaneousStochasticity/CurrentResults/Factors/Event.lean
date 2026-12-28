module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
import SpontaneousStochasticity.CurrentResults.Factors.Budget
import SpontaneousStochasticity.CurrentResults.Factors.Moments
import SpontaneousStochasticity.Cellprob.DyadicGrowth
import SpontaneousStochasticity.Model.OmegaReg.Measurable

/-! # Simultaneous almost sure bounds for the dyadic sequence -/

public section

namespace SpontaneousStochasticity.CurrentResults.Factors

open Cellprob MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {γ c : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)

private theorem good_of_le {F G : ℕ → ℝ≥0∞}
    (h1 : ∀ i, 1 ≤ F i) (hle : ∀ i, F i ≤ G i) (hG : GoodFactors G) :
    GoodFactors F :=
  ⟨fun i => ⟨h1 i, (hle i).trans_lt (hG.1 i).2⟩,
    (liminf_le_liminf (Eventually.of_forall hle)).trans_lt hG.2.1,
    (iSup_mono fun i => ENNReal.div_le_div_right (hle i) _).trans_lt hG.2.2⟩

private theorem ae_all_exponents (μ : Measure (OmegaReg d γ))
    (h : ∀ a δ : ℝ, γ < a → 0 < δ → ∀ᵐ k ∂μ, GoodFactors (dyadicBudget hg k a δ)) :
    ∀ᵐ k ∂μ, ∀ a δ : ℝ, γ < a → 0 < δ → GoodFactors (dyadicBudget hg k a δ) := by
  have hr (q : {q : ℚ // γ < (q : ℝ)}) (r : {r : ℚ // 0 < (r : ℝ)}) :
      ∀ᵐ k ∂μ, GoodFactors (dyadicBudget hg k q.val r.val) :=
    h q.val r.val q.property r.property
  filter_upwards [ae_all_iff.2 (fun q => ae_all_iff.2 (hr q))] with k hk
  intro a δ ha hδ
  obtain ⟨q, hq, hqa⟩ := exists_rat_btwn ha
  obtain ⟨r, hr, hrδ⟩ := exists_rat_btwn hδ
  exact good_of_le (one_le_budget hg k a δ) (budget_antitone hg k hqa.le hrδ.le)
    (hk ⟨q, hq⟩ ⟨r, hr⟩)

private theorem ae_good (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d γ c P) (a δ : ℝ) {B : ℝ≥0∞} (hB : B < ⊤)
    (hm : ∀ i : ℕ, (∫⁻ k : OmegaReg d γ, dyadicBudget hg k a δ i ^ (2 : ℕ)
      ∂Measure.comap Subtype.val P.toMeasure) ≤ B) :
    ∀ᵐ k : OmegaReg d γ ∂Measure.comap Subtype.val P.toMeasure,
      GoodFactors (dyadicBudget hg k a δ) := by
  let μ := Measure.comap (Subtype.val : OmegaReg d γ → ShellSequence d) P.toMeasure
  let F (i : ℕ) (k : OmegaReg d γ) := dyadicBudget hg k a δ i
  have h := cellprob_ae_dyadic_growth μ (F := F) (G := F) (a := fun _ => 1)
    (measurable_budget hg P hP a δ) (fun _ => ENNReal.one_lt_top)
    (fun _ _ => le_of_eq (one_mul _).symm) hB hm
  filter_upwards [h] with k hk
  exact ⟨fun i => ⟨one_le_budget hg k a δ i, hk.1 i⟩, hk.2⟩

/-- On one measurable event of full measure in the original sequence space,
all admissible exponent pairs give finite budgets with the two growth bounds. -/
theorem budget_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ g : {t : ℝ // 0 < t ∧ t ≤ 1 / 32},
      ∀ (γ : ℝ) (h : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
        ShellLaw d γ c P →
        ∃ B : Set (ShellSequence d), MeasurableSet B ∧ P.toMeasure B = 1 ∧ B ⊆ OmegaReg d γ ∧
          ∀ k : OmegaReg d γ, k.1 ∈ B → ∀ a δ : ℝ, γ < a → 0 < δ →
            GoodFactors (dyadicBudget ⟨h.1, h.2.trans g.2.2⟩ k a δ) := by
  obtain ⟨g, hm⟩ := budget_second_moment d hd c hc
  refine ⟨g, ?_⟩
  intro γ h P hP
  let hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32 := ⟨h.1, h.2.trans g.2.2⟩
  let f : OmegaReg d γ → ShellSequence d := Subtype.val
  let μ := Measure.comap f P.toMeasure
  let : IsProbabilityMeasure μ := cellprob_isProbabilityMeasure_regular P hP
  have hall := ae_all_exponents hγ μ fun a δ ha hδ => by
    obtain ⟨C, hC, hbound⟩ := hm γ h a δ ha hδ
    exact ae_good hγ P hP a δ hC (hbound P hP)
  obtain ⟨A, hfull, hA, hgood⟩ := hall.exists_measurable_mem
  have hf : MeasurableEmbedding f :=
    MeasurableEmbedding.subtype_coe (Model.omegaReg_measurableSet γ)
  refine ⟨f '' A, hf.measurableSet_image' hA, ?_, ?_, ?_⟩
  · rw [← Measure.comap_apply f hf.injective (fun _ hs => hf.measurableSet_image' hs) _ hA]
    exact (mem_ae_iff_prob_eq_one hA).1 hfull
  · rintro _ ⟨k, _, rfl⟩
    exact k.property
  · rintro k ⟨j, hj, he⟩
    obtain rfl := hf.injective (show f j = f k from he)
    exact hgood j hj

end SpontaneousStochasticity.CurrentResults.Factors
