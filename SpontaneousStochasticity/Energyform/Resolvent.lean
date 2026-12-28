module

public import SpontaneousStochasticity.Energyform.ResolventExhaustion
import SpontaneousStochasticity.Energyform.EnergyIdentity
import SpontaneousStochasticity.Energyform.Uniqueness

/-! # The whole-space weak and path resolvents for all L² loads -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization Interfaces.Energyform MeasureTheory MarkovProcess.Semigroup
open Set TopologicalSpace Filter
open scoped BoundedContinuousFunction Distributions ENNReal NNReal Topology

variable {d : ℕ} {gamma : ℝ} (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (lam : PositiveShift)

private theorem testL2_ae (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ⇑φ =ᵐ[volume] ⇑(energyform_testL2 φ) := by
  have he : ⇑(energyform_testL2 φ) =ᵐ[volume.restrict Set.univ] ⇑φ := by
    rw [energyform_testL2]
    exact MemLp.coeFn_toLp _
  simpa only [Measure.restrict_univ] using he.symm

/-- Extending from compact smooth loads in L² preserves the value and gradient
classes of the weak solution and identifies its value with the semigroup
Laplace transform. -/
theorem dissResolvent_density
    (f : ScalarL2 (Set.univ : Set (Vec d)))
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : Interfaces.Invariance.isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S) :
    ∃ u, isWholeSpaceWeakResolvent hg j nu lam f u ∧ u.1 = S.resolvent lam f := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨_, solution, _, _, hu⟩ :=
    dissResolvent_exhaustion_weak hg j nu lam hd lam.property f
  let u := (solution.toScalarL2, wholeGradientIso solution.gradToHilbertVectorL2)
  refine ⟨u, hu, ?_⟩
  obtain ⟨fₙ, hmem, hf⟩ :=
    mem_closure_iff_seq_limit.1 (denseRange_energyform_testL2 f)
  choose φ hφ using hmem
  have hsolve (n : ℕ) :
      ∃ v, isWholeSpaceWeakResolvent hg j nu lam (fₙ n) v ∧ v.1 = S.resolvent lam (fₙ n) := by
    rw [← hφ n]
    let B : Vec d →ᵇ ℝ := φ n
    exact dissResolvent_exhaustion hd hg j nu lam B (energyform_testL2 (φ n))
      (testL2_ae (φ n)) S hS
  choose v hv hrep using hsolve
  let U := (u.1, wholeGradientIso.symm u.2)
  let V (n : ℕ) := ((v n).1, wholeGradientIso.symm (v n).2)
  have he : isWholeSpaceWeakResolvent hg j nu lam f (U.1, wholeGradientIso U.2) := by
    simpa only [U, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta] using hu
  have hev (n : ℕ) :
      isWholeSpaceWeakResolvent hg j nu lam (fₙ n) ((V n).1, wholeGradientIso (V n).2) := by
    simpa only [V, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta] using hv n
  have hbound (n : ℕ) := wholeWeakResolvent_norm_bounds hd lam.property
    (wholeWeakResolvent_sub (hev n) he)
  have hdiff : Tendsto (fun n => ‖fₙ n - f‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hf
  have ht (n : ℕ) : ‖V n - U‖ ≤
      max (lam : ℝ)⁻¹ (Real.sqrt (nu.1⁻¹ * (lam : ℝ)⁻¹)) * ‖fₙ n - f‖ := by
    rw [Prod.norm_def]
    exact max_le
      ((hbound n).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((hbound n).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have htV : Tendsto V atTop (𝓝 U) := by
    apply tendsto_sub_nhds_zero_iff.1
    have hmul := hdiff.const_mul (max (lam : ℝ)⁻¹ (Real.sqrt (nu.1⁻¹ * (lam : ℝ)⁻¹)))
    rw [mul_zero] at hmul
    exact squeeze_zero_norm ht hmul
  have ht₁ := (continuous_fst.tendsto U).comp htV
  have ht₂ := ((S.resolvent lam).continuous.tendsto f).comp hf
  apply tendsto_nhds_unique ht₁
  exact ht₂.congr (fun n => (hrep n).symm)

/-- Whole-space resolvent existence, Laplace representation, and energy. -/
theorem dissResolventStmt_cond
    (h_invariance : Interfaces.Invariance.dissInvarianceIiStmt) : dissResolventStmt := by
  refine ⟨?_, ?_, dissResolventEnergyStmt_cond⟩
  · intro d hd gamma hg j nu lam hlam f
    let shift : PositiveShift := ⟨lam, hlam⟩
    obtain ⟨S, hS, _⟩ := (h_invariance.2 d hd gamma hg).1 j nu
    obtain ⟨v, hv, _⟩ := dissResolvent_density hd hg j nu shift f S hS
    exact ⟨v, hv, fun _ hu => dissResolvent_unique hd hlam hu hv⟩
  · intro d hd gamma hg j nu lam hlam f u hu S hS
    let shift : PositiveShift := ⟨lam, hlam⟩
    obtain ⟨v, hv, hV⟩ := dissResolvent_density hd hg j nu shift f S hS
    refine ⟨S.integrableOn_laplaceIntegrand hlam f, ?_⟩
    rw [dissResolvent_unique hd hlam hu hv, hV]
    exact S.resolvent_apply shift f

end SpontaneousStochasticity.Energyform
