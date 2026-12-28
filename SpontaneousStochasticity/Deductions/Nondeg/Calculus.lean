module

public import SpontaneousStochasticity.Deductions.Nondeg.Action
import SpontaneousStochasticity.Riesz.MultiplierCutoffGradient
import SpontaneousStochasticity.Riesz.CyclicMultiplier
import SpontaneousStochasticity.Riesz.MultiplierLimit
import SpontaneousStochasticity.Riesz.MultiplierDerivative
import SpontaneousStochasticity.Deductions.Spectral.Generator

/-! # The matrix calculus for a general stationary action

The generators give the frequency vector. Truncating the singularity in
the inverse divergence produces gradients converging to each column.
-/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open MeasureTheory Homogenization TranslationSpectral Riesz EuclideanProjection Filter
  Algsuperdiff.Probability.Stationary
open scoped ENNReal Topology ComplexInnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]
variable [ContinuousOrbits d μ]

private theorem freq_sum (i : Fin d) (ξ : Freq d) :
    (∑ j, (euclideanGradientSymbol ξ i j : ℂ) * ((ξ j : ℂ) * Complex.I)) =
      (ξ i : ℂ) * Complex.I := by
  by_cases hz : ξ = 0
  · simp [hz, euclideanGradientSymbol_zero]
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have he (j : Fin d) :
      euclideanGradientSymbol ξ i j * ξ j = (ξ i / ‖ξ‖ ^ 2) * ξ j ^ 2 := by
    simp only [euclideanGradientSymbol]
    ring
  simp_rw [← mul_assoc, ← Complex.ofReal_mul, he]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq, div_mul_cancel₀ _ hn]

/-- The multiplier fixes every strong gradient by the joint generator formula. -/
theorem fixes (g : Lp ℂ 2 μ) (v : Fin d → Lp ℂ 2 μ)
    (hv : ∀ i, HasDerivAt (fun t : ℝ => U (t • EuclideanSpace.single i (1 : ℝ)) g) (v i) 0)
    (i : Fin d) : ∑ j, entry i j (v j) = v i := by
  let ν : Measure (Freq d) := unitaryCoefficientMeasure (U (d := d)) Uzero Uadd g (Ucont g)
  let b (j : Fin d) (ξ : Freq d) := (ξ j : ℂ) * Complex.I
  let a (j : Fin d) (ξ : Freq d) := (euclideanGradientSymbol ξ i j : ℂ)
  have he (j : Fin d) : ∃ h : MemLp (b j) 2 ν, v j = unitarySpectralApply U Uzero Uadd Ucont g _ h := by
    have e : b j = fun ξ : Freq d =>
        (inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) : ℂ) * Complex.I := by
      funext ξ
      simp [b, EuclideanSpace.inner_single_right]
    rw [e]
    apply Spectral.unitarySpectralApply_generator
    simpa only [zero_add, zero_smul, Uzero] using!
      (hasDerivAt_iff_tendsto_slope_zero.mp (hv j))
  choose hb hve using he
  have hab (j : Fin d) : MemLp (fun ξ => a j ξ * b j ξ) 2 ν :=
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 2
      (memLp_top_of_bound (measurable_complexGradientSymbol_entry i j).aestronglyMeasurable
        1 (ae_of_all _ (norm_complexGradientSymbol_entry_le i j))) (hb j)
  have hcomp (j : Fin d) : entry i j (v j) = unitarySpectralApply U Uzero Uadd Ucont g _ (hab j) := by
    rw [hve j]
    exact unitaryBoundedMultiplier_spectralApply U Uzero Uadd Ucont g (a j) (b j)
      (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j)
      (hb j) (hab j)
  simp_rw [hcomp]
  rw [hve i]
  unfold unitarySpectralApply
  rw [← map_sum]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (fun j => (hab j).toLp _),
    ae_all_iff.2 (fun j => (hab j).coeFn_toLp), (hb i).coeFn_toLp] with ξ h₁ h₂ h₃
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  rw [Finset.sum_apply]
  simp only [h₂]
  exact freq_sum i ξ

private theorem cutoff_id (ε : ℝ) (i j : Fin d) (ξ : Freq d) :
    (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ)) : ℂ) * Complex.I *
      rieszCutoffPotentialSymbol ε j ξ = rieszCutoffGradientEntry ε i j ξ := by
  simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, rieszCutoffPotentialSymbol,
    rieszCutoffGradientEntry, euclideanGradientSymbol, Complex.ofReal_div, Complex.ofReal_mul]
  split
  · rw [← mul_div_assoc]
    congr 1
    calc
      _ = -((ξ i : ℂ) * (ξ j : ℂ)) * (Complex.I ^ 2) := by ring
      _ = _ := by rw [Complex.I_sq, mul_neg_one, neg_neg]
  · exact mul_zero _

/-- Each column is a strong limit of gradients of cutoff potentials. -/
theorem column (j : Fin d) (f : Lp ℂ 2 μ) :
    ∃ (g : ℕ → Lp ℂ 2 μ) (v : ℕ → Fin d → Lp ℂ 2 μ),
      (∀ n i, HasDerivAt (fun t : ℝ => U (t • EuclideanSpace.single i (1 : ℝ)) (g n)) (v n i) 0) ∧
      ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (entry i j f)) := by
  let ε (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  have hp (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨fun n => unitaryBoundedMultiplier U Uzero Uadd Ucont _
      (measurable_rieszCutoffPotentialSymbol _ j) (norm_rieszCutoffPotentialSymbol_le (hp n) j) f,
    fun n i => unitaryBoundedMultiplier U Uzero Uadd Ucont _
      (measurable_rieszCutoffGradientEntry (ε n) i j) (norm_rieszCutoffGradientEntry_le _ i j) f,
    ?_, ?_⟩
  · intro n i
    let ν : Measure (Freq d) := unitaryCoefficientMeasure (U (d := d)) Uzero Uadd f (Ucont f)
    have hm : MemLp (rieszCutoffPotentialSymbol (ε n) j) 2 ν :=
      MemLp.of_bound (measurable_rieszCutoffPotentialSymbol _ _).aestronglyMeasurable _
        (ae_of_all _ (norm_rieszCutoffPotentialSymbol_le (hp n) j))
    have hv : MemLp (rieszCutoffGradientEntry (ε n) i j) 2 ν :=
      MemLp.of_bound (measurable_rieszCutoffGradientEntry _ _ _).aestronglyMeasurable _
        (ae_of_all _ (norm_rieszCutoffGradientEntry_le _ _ _))
    dsimp only
    rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f hm,
        unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f hv]
    have he := funext (cutoff_id (ε n) i j)
    have h := hasDerivAt_unitarySpectralApply U Uzero Uadd Ucont f
      (EuclideanSpace.single i (1 : ℝ)) _ hm (he.symm ▸ hv)
    have eq : unitarySpectralApply U Uzero Uadd Ucont f _ (he.symm ▸ hv) =
        unitarySpectralApply U Uzero Uadd Ucont f _ hv := by
      unfold unitarySpectralApply
      congr 1
      exact MemLp.toLp_congr _ _ (ae_of_all _ (congrFun he))
    rw [eq] at h
    exact h
  · intro i
    refine tendsto_unitaryBoundedMultiplier_of_bounded_ae U Uzero Uadd Ucont
      (fun n => rieszCutoffGradientEntry (ε n) i j) (fun _ => measurable_rieszCutoffGradientEntry _ i j)
      _ (measurable_complexGradientSymbol_entry i j) (fun _ => norm_rieszCutoffGradientEntry_le _ i j)
      (norm_complexGradientSymbol_entry_le i j) f ?_
    refine ae_of_all _ fun ξ => ?_
    by_cases hz : ξ = 0
    · subst ξ
      simp [rieszCutoffGradientEntry, euclideanGradientSymbol_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_lt_const (norm_pos_iff.mpr hz)] with n hn
    simp only [rieszCutoffGradientEntry, ite_eq_left hn]

/-- The real symmetric entries give a self-adjoint matrix. -/
theorem entry_pair (i j : Fin d) (f g : Lp ℂ 2 μ) :
    ⟪entry j i f, g⟫ = ⟪f, entry i j g⟫ := by
  have hs : (entry (μ := μ) j i).toLinearMap.IsSymmetric := by
    apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro v
    rw [← inner_conj_symm, Complex.conj_conj]
    change ⟪v, entry j i v⟫ = (starRingEnd ℂ) ⟪v, entry j i v⟫
    unfold entry
    rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ v
      (MemLp.of_bound (measurable_complexGradientSymbol_entry j i).aestronglyMeasurable 1
        (ae_of_all _ (norm_complexGradientSymbol_entry_le j i))),
      inner_unitarySpectralApply, integral_complex_ofReal, Complex.conj_ofReal]
  have he : entry (μ := μ) j i = entry i j := by
    unfold entry
    have h : (fun ξ : Freq d => (euclideanGradientSymbol ξ j i : ℂ)) =
        fun ξ => (euclideanGradientSymbol ξ i j : ℂ) := by
      funext ξ
      simp only [euclideanGradientSymbol, mul_comm (ξ j) (ξ i)]
    congr
  exact (hs f g).trans (congrArg (fun T => ⟪f, T g⟫) he)

end

end SpontaneousStochasticity.Deductions.Nondeg
