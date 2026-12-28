module

public import SpontaneousStochasticity.Scalar.GlobalGradient
public import SpontaneousStochasticity.Deductions.Compact.StrongLimit
public import SpontaneousStochasticity.Scalar.Uniqueness
import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Scalar.Variance

/-! # The finite-time energy identities and the reversed-flow scalar representation -/

public section

namespace SpontaneousStochasticity.Scalar

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Set
open Interfaces.Energyform Interfaces.Invariance Interfaces.Scalar
open scoped NNReal

/-- Two weak solutions of the same Cauchy problem agree at each time on the horizon. -/
theorem scalar_weakOn_unique_cond (h_cutoff : dissCutoffStmt) (h_test : dissTestExtensionStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) {T : ℝ≥0} (hT : 0 < T)
    {f : ScalarL2 (Set.univ : Set (Vec d))}
    {theta₁ theta₂ : ℝ≥0 → ScalarL2 (Set.univ : Set (Vec d))}
    {D₁ D₂ : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (h₁ : isViscousScalarOn hg j nu T f theta₁ D₁) (h₂ : isViscousScalarOn hg j nu T f theta₂ D₂) :
    EqOn theta₁ theta₂ (Icc 0 T) := by
  have hw := scalar_weakOn_sub hg j nu T h₁ h₂
  obtain ⟨_, _, hW⟩ :=
    dissipationUniquenessStmt_cond h_cutoff h_test d hd gamma hg j T hT nu _ _ hw
  intro t ht
  have h := (hW (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩).2.2.2.2
  simpa only [Real.toNNReal_coe, sub_eq_zero] using h

/-- Viscous existence, uniqueness, and the exact energy identity. -/
theorem dissipationIStmt_cond (h_invariance : dissInvarianceIiStmt)
    (h_resolvent : dissResolventStmt) (h_cutoff : dissCutoffStmt) (h_test : dissTestExtensionStmt) :
    dissipationIStmt := by
  intro d hd gamma hg j f T hT nu
  obtain ⟨theta, D, horbit, hweak, henergy⟩ :=
    dissipationOrbitsStmt_cond h_invariance h_resolvent d hd gamma hg j f T hT nu
  refine ⟨theta, D, horbit, hweak, ?_, henergy⟩
  exact fun theta' D' h => scalar_weakOn_unique_cond h_cutoff h_test hd hg j nu hT h hweak

/-- Both clauses of the energy proposition.
Assumes the invariance, resolvent, cutoff, and test extension statements. -/
theorem dissipationStmt_cond (h_invariance : dissInvarianceIiStmt)
    (h_resolvent : dissResolventStmt) (h_cutoff : dissCutoffStmt) (h_test : dissTestExtensionStmt) :
    dissipationStmt :=
  ⟨dissipationIStmt_cond h_invariance h_resolvent h_cutoff h_test,
    Deductions.Compact.dissipationIi h_invariance⟩

private theorem scalar_reverse_coeff {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j rev : OmegaReg d gamma)
    (hrev : rev.1 = ShellField.negateSequence j.1) (nu : {v : ℝ // 0 < v}) (x : Vec d) :
    nu.1 • (1 : Mat d) + anchoredStream hg rev x = nu.1 • (1 : Mat d) - anchoredStream hg j x := by
  have he : rev = Gauge.negateOmegaReg j := Subtype.ext hrev
  rw [he, Gauge.anchoredStream_negate_omegaReg, sub_eq_add_neg]

/-- The reversed-flow scalar restricts to the finite-horizon weak solution
with the coefficient of the reversed viscous law. -/
theorem scalar_reverse_weakOn {d : ℕ} {gamma : ℝ}
    {hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32} {j rev : OmegaReg d gamma}
    (hrev : rev.1 = ShellField.negateSequence j.1) {nu : {v : ℝ // 0 < v}}
    {f : ScalarL2 (Set.univ : Set (Vec d))} {theta : ℝ≥0 → ScalarL2 (Set.univ : Set (Vec d))}
    {D : ScalarGradient d} (h : IsViscousScalar hg j nu f theta D) {T : ℝ≥0} (hT : 0 < T) :
    isViscousScalarOn hg rev nu T f theta D.1 := by
  obtain ⟨hc, h0, hgrad, hw⟩ := h
  refine ⟨hc.continuousOn, h0, ⟨D.2 (T : ℝ) (NNReal.coe_pos.mpr hT), ?_⟩, ?_⟩
  · exact ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hgrad
  · intro t _ phi
    simpa only [scalar_reverse_coeff hg j rev hrev nu] using hw t phi

/-- The viscous and inviscid scalars are represented by the reversed path family. -/
theorem scalarStmt_cond (h_invariance : dissInvarianceIiStmt)
    (h_resolvent : dissResolventStmt) (h_cutoff : dissCutoffStmt) (h_test : dissTestExtensionStmt) :
    scalarStmt := by
  unfold scalarStmt
  dsimp only
  intro d hd gamma hg
  obtain ⟨hSV, hS⟩ := h_invariance.2 d hd gamma hg
  constructor
  · intro j rev hrev f nu
    obtain ⟨S, hSrev, _⟩ := hSV rev nu
    obtain ⟨D, hgrad, hlocal, _⟩ := scalar_global_gradient_cond h_resolvent hd hg rev nu S hSrev f
    constructor
    · refine ⟨fun t => S t f, D, S.continuous f, S.zero_apply f, hgrad, ?_⟩
      intro t phi
      have hw := (hlocal t).2.2.2 t le_rfl phi
      simpa only [scalar_reverse_coeff hg j rev hrev nu] using hw
    · intro theta E htheta
      have he : theta = fun t => S t f := by
        funext t
        let T : ℝ≥0 := t + 1
        have hT : 0 < T := by positivity
        exact scalar_weakOn_unique_cond h_cutoff h_test hd hg rev nu hT
          (scalar_reverse_weakOn hrev htheta hT) (hlocal T) ⟨zero_le, le_self_add⟩
      rw [he]
      exact (hSrev f).1
  · intro P A hreg L hL _ rev _ f
    obtain ⟨S, hSrev, _⟩ := hS P A hreg L hL rev
    exact ⟨fun t => S t f, (hSrev f).1, fun _ h => scalar_pathOrbit_unique h (hSrev f).1⟩

/-- The dissipated energy of any reversed-stream weak solution equals its exact energy
gap. -/
theorem scalarDissipation_eq_energyGap_cond (h_invariance : dissInvarianceIiStmt)
    (h_resolvent : dissResolventStmt) (h_cutoff : dissCutoffStmt) (h_test : dissTestExtensionStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})
    (f : ScalarL2 (Set.univ : Set (Vec d))) (theta : ℝ≥0 → ScalarL2 (Set.univ : Set (Vec d)))
    (D : ScalarGradient d) (h : IsViscousScalar hg j nu f theta D) (T : ℝ≥0) (hT : 0 < T) :
    ‖f‖ ^ 2 - ‖theta T‖ ^ 2 = scalarDissipation nu T D := by
  let rev := Gauge.negateOmegaReg j
  have hOn : isViscousScalarOn hg rev nu T f theta D.1 := scalar_reverse_weakOn rfl h hT
  have hOrbit := ((scalarStmt_cond h_invariance h_resolvent h_cutoff h_test d hd gamma hg).1
    j rev rfl f nu).2 theta D h
  obtain ⟨E, hE, henergy⟩ :=
    energyIdentityStmt_cond h_invariance h_resolvent d hd gamma hg rev f T hT nu theta hOrbit
  have he : E =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))] D.1 := by
    filter_upwards [hE.2, hOn.2.2.1.2] with s h₁ h₂
    exact scalar_weak_gradient_unique h₁ h₂
  change ‖f‖ ^ 2 - ‖theta T‖ ^ 2 = 2 * nu.1 * (∫ s in (0 : ℝ)..(T : ℝ), ‖D.1 s‖ ^ 2)
  rw [henergy]
  congr 1
  rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (he.mono fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx)

end SpontaneousStochasticity.Scalar
