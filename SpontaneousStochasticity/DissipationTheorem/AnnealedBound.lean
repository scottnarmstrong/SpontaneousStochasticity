module

public import SpontaneousStochasticity.DissipationTheorem.ObservationScale
public import SpontaneousStochasticity.DissipationTheorem.PairBound
public import Mathlib.MeasureTheory.Measure.Comap

/-! # Averaging the quenched retained-energy bound -/

public section

namespace SpontaneousStochasticity.DissipationTheorem

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

/-- A measurable full-probability event carries the pulled-back probability law. -/
theorem dissipation_probability_comap {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {A : Set Ω} (hA : MeasurableSet A)
    (hfull : P.toMeasure A = 1) :
    IsProbabilityMeasure (P.toMeasure.comap (Subtype.val : A → Ω)) := by
  constructor
  rw [comap_subtype_coe_apply hA, image_univ, Subtype.range_coe, hfull]

/-- Average the small-separation estimate on the Gaussian event, using the
trivial pairing bound on its complement. -/
theorem dissipation_annealed_retained_of_ball {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : ProbabilityMeasure Ω) {A E : Set Ω} (hA : MeasurableSet A)
    (hfull : P.toMeasure A = 1) (hE : MeasurableSet E) (hEA : E ⊆ A)
    {b ε : ℝ} (hε₁ : ε < 1) (hprob : ENNReal.ofReal (1 - ε) ≤ P.toMeasure E)
    {gamma cstar : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hc : 0 < cstar)
    (a ell : {r : ℝ // 0 < r})
    (L : A → Vec d → PathLaw d)
    (f : Lp ℝ 2 (volume.restrict (univ : Set (Vec d))))
    (hs : ∃ z : Vec d, ∀ᵐ x ∂volume,
      ell.1 < ‖WithLp.toLp 2 (x - z)‖ → f x = 0)
    (T : ℝ≥0) (hT : 0 < T) (hR : inviscidSpreadingLength hg hc T = a.1 * ell.1)
    (hball : ∀ j : A, j.1 ∈ E → ∀ y : Vec d,
      (rescaledTimeLaw hg hc T hT (L j 0)).toMeasure.real
        {z | euclideanDist z y ≤ 2 / a.1} ≤ b) :
    let μ := P.toMeasure.comap (Subtype.val : A → Ω)
    let pair := fun j : A =>
      let law := (L j 0).toMeasure
      ∫ w : ContinuousPath (Vec d) × ContinuousPath (Vec d),
        Interfaces.Autocorr.scalarAutocorrelation f (w.1 T - w.2 T) ∂(law.prod law)
    Integrable pair μ →
      (∫ j, pair j ∂μ) ≤ (b + ε) * ‖f‖ ^ 2 := by
  intro μ pair hpair
  let G : Set A := Subtype.val ⁻¹' E
  have hG : MeasurableSet G := measurable_subtype_coe hE
  have hμG : μ G = P.toMeasure E := by
    rw [comap_subtype_coe_apply hA]
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hx
      exact ⟨⟨x, hEA hx⟩, hx, rfl⟩
  let : IsProbabilityMeasure μ := dissipation_probability_comap P hA hfull
  have hmassG : 1 - ε ≤ μ.real G := by
    have := ENNReal.toReal_mono (measure_ne_top μ G) (hμG ▸ hprob)
    simpa only [ENNReal.toReal_ofReal (sub_nonneg.mpr hε₁.le), measureReal_def] using this
  have hmassGc : μ.real Gᶜ ≤ ε := by
    rw [measureReal_compl hG, probReal_univ]
    linarith only [hmassG]
  have hmeasureG : μ.real G ≤ 1 := by
    rw [← probReal_univ (μ := μ)]
    exact measureReal_mono (subset_univ _)
  have hGne : G.Nonempty := by
    by_contra! h
    have hzero : μ.real G = 0 := by rw [h, measureReal_empty]
    linarith only [hmassG, hzero, hε₁]
  have hb : 0 ≤ b := by
    obtain ⟨j, hj⟩ := hGne
    exact ENNReal.toReal_nonneg.trans (hball j hj 0)
  have hRpos : 0 < inviscidSpreadingLength hg hc T := by rw [hR]; exact mul_pos a.2 ell.2
  have hratio : inviscidSpreadingLength hg hc T * (2 / a.1) = 2 * ell.1 := by
    rw [hR]
    field_simp [a.2.ne']
  let K := ‖f‖ ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  have hon (j : A) (hj : j ∈ G) : pair j ≤ b * K := by
    refine (dissipation_pair_le (L j 0) T ell.1 f hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ hK
    rw [← hratio]
    exact dissipation_pair_smallBall hg hc T hT (L j 0) (2 / a.1) b hb hRpos (hball j hj)
  have hall (j : A) : pair j ≤ K := by
    refine (dissipation_pair_le (L j 0) T ell.1 f hs).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (measureReal_le_one (μ := _)) hK
  calc
    (∫ j, pair j ∂μ) ≤ ∫ j, (G.indicator (fun _ => b * K) j +
        Gᶜ.indicator (fun _ => K) j) ∂μ := by
      have hB : Integrable (G.indicator (fun _ => b * K)) μ :=
        (integrable_const _).indicator hG
      have hC : Integrable (Gᶜ.indicator (fun _ => K)) μ :=
        (integrable_const _).indicator hG.compl
      apply integral_mono hpair (hB.add hC)
      intro j
      by_cases hj : j ∈ G
      · simpa only [Pi.add_apply, indicator_of_mem hj, indicator_of_notMem (notMem_compl_iff.mpr hj),
          add_zero] using hon j hj
      · simpa only [Pi.add_apply, indicator_of_notMem hj, indicator_of_mem (show j ∈ Gᶜ from hj),
          zero_add] using hall j
    _ = μ.real G * (b * K) + μ.real Gᶜ * K := by
      rw [integral_add ((integrable_const _).indicator hG)
        ((integrable_const _).indicator hG.compl), integral_indicator_const _ hG,
        integral_indicator_const _ hG.compl, smul_eq_mul, smul_eq_mul]
    _ ≤ 1 * (b * K) + ε * K := add_le_add
      (mul_le_mul_of_nonneg_right hmeasureG (mul_nonneg hb hK))
      (mul_le_mul_of_nonneg_right hmassGc hK)
    _ = (b + ε) * K := by ring

end SpontaneousStochasticity.DissipationTheorem
