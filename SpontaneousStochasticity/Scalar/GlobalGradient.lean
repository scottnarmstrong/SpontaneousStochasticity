module

public import SpontaneousStochasticity.Scalar.Orbits
public import SpontaneousStochasticity.Statements.Defs.ScalarDissipation
import Mathlib.Algebra.Order.Floor.Ring

/-! # Compatibility of weak gradients across finite time horizons -/

public section

namespace SpontaneousStochasticity.Scalar

open Homogenization MarkovProcess.Semigroup MeasureTheory Set
open Interfaces.Energyform Interfaces.Invariance Interfaces.Scalar
open scoped NNReal

/-- An almost-everywhere change of the time gradient on the horizon preserves the weak equation. -/
theorem scalar_weakOn_congr_gradient {d : ℕ} {gamma : ℝ}
    {hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32} {j : OmegaReg d gamma}
    {nu : {v : ℝ // 0 < v}} {T : ℝ≥0} {f : ScalarL2 (Set.univ : Set (Vec d))}
    {theta : ℝ≥0 → ScalarL2 (Set.univ : Set (Vec d))}
    {D E : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (h : isViscousScalarOn hg j nu T f theta D)
    (he : D =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))] E) :
    isViscousScalarOn hg j nu T f theta E := by
  obtain ⟨hc, h0, hgradient, hw⟩ := h
  have hm := hgradient.1
  have hWeak := hgradient.2
  refine ⟨hc, h0, ⟨(memLp_congr_ae he).mp hm, ?_⟩, ?_⟩
  · filter_upwards [hWeak, he] with s hs hds
    rwa [← hds]
  · intro t ht phi
    rw [hw t ht phi]
    congr 1
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr ht))
      le_rfl) he] with s hs
    rw [hs]

/-- The gradient is uniquely determined as a time `L²` class. -/
private theorem scalar_exists_unique_timeGradient_cond (h_resolvent : dissResolventStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (T : ℝ≥0)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S)
    (f : ScalarL2 (Set.univ : Set (Vec d))) :
    ∃! D : Lp (Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) 2
        (volume.restrict (Ioo (0 : ℝ) (T : ℝ))),
      isViscousScalarOn hg j nu T f (fun t => S t f) D := by
  obtain ⟨D, hD, _⟩ := scalar_orbit_energy_cond h_resolvent hd hg j nu T S hS f
  let hmem := hD.2.2.1.1
  let D₀ := hmem.toLp D
  have hD₀ : isViscousScalarOn hg j nu T f (fun t => S t f) D₀ :=
    scalar_weakOn_congr_gradient hD hmem.coeFn_toLp.symm
  refine ⟨D₀, hD₀, ?_⟩
  intro E hE
  apply Lp.ext
  filter_upwards [hD₀.2.2.1.2, hE.2.2.1.2] with s h₀ h₁
  exact scalar_weak_gradient_unique h₁ h₀

/-- The compatible finite-horizon spatial gradients determine one global
locally square-integrable gradient of the viscous path orbit. -/
theorem scalar_global_gradient_cond (h_resolvent : dissResolventStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S)
    (f : ScalarL2 (Set.univ : Set (Vec d))) :
    ∃ D : ScalarGradient d,
      (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
        HasWeakGradientOn Set.univ (⇑(S s.toNNReal f)) (fun x => WithLp.ofLp (D.1 s x))) ∧
      (∀ T : ℝ≥0, isViscousScalarOn hg j nu T f (fun t => S t f) D.1) ∧
      ∀ T : ℝ≥0, ‖f‖ ^ 2 - ‖S T f‖ ^ 2 = scalarDissipation nu T D := by
  classical
  let horizon (n : ℕ) : ℝ≥0 := n + 1
  let localD (n : ℕ) := (scalar_exists_unique_timeGradient_cond h_resolvent hd hg j nu
    (horizon n) S hS f).exists.choose
  have hlocal (n : ℕ) : isViscousScalarOn hg j nu (horizon n) f (fun t => S t f) (localD n) :=
    (scalar_exists_unique_timeGradient_cond h_resolvent hd hg j nu (horizon n) S hS f).exists.choose_spec
  let D (s : ℝ) := localD ⌈s⌉₊ s
  have hforall : ∀ᵐ s ∂(volume : Measure ℝ), ∀ n : ℕ, s ∈ Ioo (0 : ℝ) (horizon n : ℝ) →
      HasWeakGradientOn Set.univ (⇑(S s.toNNReal f)) (fun x => WithLp.ofLp (localD n s x)) := by
    apply ae_all_iff.mpr
    intro n
    exact (ae_restrict_iff' measurableSet_Ioo).mp (hlocal n).2.2.1.2
  have hlarge (s : ℝ) : s < (horizon ⌈s⌉₊ : ℝ) := by
    have h := Nat.le_ceil s
    simp only [horizon, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    linarith only [h]
  have hDWeak : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      HasWeakGradientOn Set.univ (⇑(S s.toNNReal f)) (fun x => WithLp.ofLp (D s x)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact hforall.mono fun s hs hpos => hs ⌈s⌉₊ ⟨hpos, hlarge s⟩
  have hcompare (T : ℝ≥0)
      (E : ℝ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
      (hE : isScalarSpatialGradientOn T (fun t => S t f) E) :
      E =ᵐ[volume.restrict (Ioo (0 : ℝ) (T : ℝ))] D := by
    filter_upwards [hE.2, ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hDWeak] with s h₁ h₂
    exact scalar_weak_gradient_unique h₁ h₂
  have hmem (T : ℝ) (ht : 0 < T) : MemLp D 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨E, hE, _⟩ := scalar_orbit_energy_cond h_resolvent hd hg j nu T.toNNReal S hS f
    have hgrad := hE.2.2.1
    have hm := (memLp_congr_ae (hcompare T.toNNReal E hgrad)).mp hgrad.1
    rwa [Real.coe_toNNReal T ht.le] at hm
  refine ⟨⟨D, hmem⟩, hDWeak, ?_, ?_⟩
  · intro T
    obtain ⟨E, hE, _⟩ := scalar_orbit_energy_cond h_resolvent hd hg j nu T S hS f
    exact scalar_weakOn_congr_gradient hE (hcompare T E hE.2.2.1)
  · intro T
    obtain ⟨E, hE, henergy⟩ := scalar_orbit_energy_cond h_resolvent hd hg j nu T S hS f
    change ‖f‖ ^ 2 - ‖S T f‖ ^ 2 = 2 * nu.1 * (∫ s in (0 : ℝ)..(T : ℝ), ‖D s‖ ^ 2)
    rw [henergy]
    congr 1
    rw [intervalIntegral.integral_of_le T.coe_nonneg, intervalIntegral.integral_of_le T.coe_nonneg,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((hcompare T E hE.2.2.1).mono fun _ he => congrArg (fun z => ‖z‖ ^ 2) he)

end SpontaneousStochasticity.Scalar
