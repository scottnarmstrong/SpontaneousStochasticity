module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RadialDensity
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SphereMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.SourceDensity
public import SpontaneousStochasticity.Statements.Defs.Yaglom.BallMean
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsFluxLimit
public import SpontaneousStochasticity.Statements.Defs.Yaglom.TotalDissipation
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Statements.Defs.IsInviscidLimitFamily
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
public import SpontaneousStochasticity.Deductions.Balance.Model
public import SpontaneousStochasticity.Deductions.Balance.Stationary
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.Yaglom.Surface.Flux
import SpontaneousStochasticity.Yaglom.SmoothBalance.Radial
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Stationary whole-space flux limits

The fixed-viscosity balance and the strong scalar resolvent limit give both
the successive and the joint limits of the normalized third-order flux.
-/

public section

namespace SpontaneousStochasticity.Deductions.Balance

open CurrentResults Yaglom

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

private theorem global_energy_bounds {a b U V F : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hU : 0 ≤ U) (hF : 0 ≤ F)
    (h : a * U ^ 2 + b * V ^ 2 ≤ F * U) :
    U ≤ F / a ∧ V ≤ F / (2 * Real.sqrt a * Real.sqrt b) := by
  have hU' : U ≤ F / a := by
    rw [le_div_iff₀ ha]
    by_contra! hlt
    have hpos : 0 < U := by
      by_contra! hn
      have : U = 0 := le_antisymm hn hU
      rw [this, zero_mul] at hlt
      exact (not_lt_of_ge hF) hlt
    have hh := mul_lt_mul_of_pos_right hlt hpos
    have hv : 0 ≤ b * V ^ 2 := by positivity
    nlinarith only [h, hh, hv]
  refine ⟨hU', ?_⟩
  have hV' : 4 * a * (b * V ^ 2) ≤ F ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * a by positivity)
    nlinarith only [hmul, sq_nonneg (2 * a * U - F)]
  have hs : 0 < 2 * Real.sqrt a * Real.sqrt b := by positivity
  rw [le_div_iff₀ hs]
  have hsq : (V * (2 * Real.sqrt a * Real.sqrt b)) ^ 2 ≤ F ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le,
      show (2 : ℝ) ^ 2 = 4 by norm_num, mul_left_comm, mul_assoc, mul_comm] using hV'
  exact le_of_sq_le_sq hsq hF

private theorem resolvent_norm_bounds (res : Interfaces.Energyform.dissResolventStmt)
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu lam : PosReal)
    (f : WholeL2 d) (w : H1Pair d) (hw : IsWholeSpaceWeakResolvent hg j nu lam.1 f w) :
    ‖w.1‖ ≤ ‖f‖ / lam.1 ∧ ‖w.2‖ ≤ ‖f‖ / (2 * Real.sqrt lam.1 * Real.sqrt nu.1) := by
  have he := res.2.2 d hd gamma hg j nu lam.1 lam.2 f w hw
  change _ = scalarProduct (⇑f) (⇑w.1) at he
  rw [← (balance_inner_ae (Filter.EventuallyEq.rfl : (⇑f) =ᵐ[volume] ⇑f)
    (Filter.EventuallyEq.rfl : (⇑w.1) =ᵐ[volume] ⇑w.1)).2] at he
  exact global_energy_bounds lam.2 nu.2 (norm_nonneg w.1)
    (norm_nonneg f) (he.le.trans (real_inner_le_norm _ _))

private theorem molecular_term_bound {d : ℕ} (hd : 1 ≤ d) (nu lam r : PosReal)
    (f : WholeL2 d) (w : H1Pair d) (hu : ‖w.1‖ ≤ ‖f‖ / lam.1)
    (hv : ‖w.2‖ ≤ ‖f‖ / (2 * Real.sqrt lam.1 * Real.sqrt nu.1)) :
    |(4 * nu.1 / r.1) * sphereMean (molecularPair w r)| ≤
      (4 * ‖f‖^2 / Real.rpow lam.1 (3 / 2)) * (Real.sqrt nu.1 / r.1) := by
  let := directionMeasure_isProbabilityMeasure hd
  have hr : |sphereMean (molecularPair w r)| ≤ ‖w.2‖ * (2 * ‖w.1‖) := by
    simpa [sphereMean, Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := directionMeasure d)
        (.of_forall (molecular_bound w r)))
  have hl : Real.rpow lam.1 (3 / 2) = lam.1 * Real.sqrt lam.1 := by
    change lam.1 ^ (3 / 2 : ℝ) = _
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add lam.2, Real.rpow_one]
  have hc : 0 ≤ 4 * nu.1 / r.1 := by positivity [nu.2, r.2]
  rw [abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ (4 * nu.1 / r.1) * (‖w.2‖ * (2 * ‖w.1‖)) :=
      mul_le_mul_of_nonneg_left hr hc
    _ ≤ (4 * nu.1 / r.1) * (‖f‖ / (2 * Real.sqrt lam.1 * Real.sqrt nu.1) *
        (2 * (‖f‖ / lam.1))) := by
      gcongr
    _ = _ := by
      rw [hl]
      nth_rw 1 [← Real.mul_self_sqrt nu.2.le]
      have hnu : Real.sqrt nu.1 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 nu.2)
      have hlam : Real.sqrt lam.1 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 lam.2)
      field_simp [r.2.ne', lam.2.ne', hnu, hlam]

/-- The normalized diffusive contribution is bounded by the diffusive length divided by the radius. -/
theorem model_diffusive_term_bound (res : Interfaces.Energyform.dissResolventStmt) {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu lam : PosReal)
    (f : WholeL2 d) (w : H1Pair d) (hw : IsWholeSpaceWeakResolvent hg j nu lam.1 f w)
    (r : PosReal) :
    |(2 * nu.1 / r.1) * sphereMean (radialDensity w r)| ≤
      (8 * ‖f‖^2 / Real.rpow lam.1 (3 / 2)) * (Real.sqrt nu.1 / r.1) := by
  have hd' : 1 ≤ d := by omega
  have hi := (structureFunction_hasDerivAt hd' w hw.1 r).2.2.1
  have hb := resolvent_norm_bounds res hd hg j nu lam f w hw
  rw [(molecular_mean w r hi).2, show 2 * nu.1 / r.1 * (2 * sphereMean (molecularPair w r)) =
    4 * nu.1 / r.1 * sphereMean (molecularPair w r) by ring]
  apply (molecular_term_bound hd' nu lam r f w hb.1 hb.2).trans
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ‖f‖))
      (Real.rpow_nonneg lam.2.le _))
    (div_nonneg (Real.sqrt_nonneg _) r.2.le)

private theorem global_source_eq_inner {d : ℕ} (u f : WholeL2 d) (lam : PosReal) (y : EVec d) :
    sourceDensity u f lam y =
      inner ℝ (balanceIncrement u y) (balanceIncrement (f - lam.1 • u) y) :=
  (balance_inner_ae (balance_increment_ae u y) (balance_increment_ae (f - lam.1 • u) y)).2.symm

private theorem global_source_abs_le {d : ℕ} (u f : WholeL2 d) (lam : PosReal) (y : EVec d) :
    |sourceDensity u f lam y| ≤ ‖balanceIncrement u y‖ * (2 * ‖f - lam.1 • u‖) := by
  rw [global_source_eq_inner, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (balance_increment_norm_le _ _) (norm_nonneg _))

/-- Cauchy–Schwarz bounds the averaged source by the largest scalar increment on the closed ball. -/
theorem sourceDensity_ballMean_bound {d : ℕ} (hd : 1 ≤ d) (r lam : PosReal) (u f : WholeL2 d) :
    let T := fun y : EVec d => Lp.compMeasurePreserving (μ := volume.restrict (Set.univ : Set (Vec d)))
      (fun x : Vec d => x + WithLp.ofLp y)
      (by simpa only [Measure.restrict_univ] using
        measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)) u
    |(2 / (d : ℝ)) * ballMean r (sourceDensity u f lam)| ≤
      (4 / (d : ℝ)) * ‖f - lam.1 • u‖ *
        sSup ((fun y : EVec d => ‖T y - u‖) '' Metric.closedBall 0 r.1) := by
  change |(2 / (d : ℝ)) * ballMean r (sourceDensity u f lam)| ≤
    (4 / (d : ℝ)) * ‖f - lam.1 • u‖ *
      sSup ((fun y : EVec d => ‖balanceIncrement u y‖) '' Metric.closedBall 0 r.1)
  let S := sSup ((fun y : EVec d => ‖balanceIncrement u y‖) '' Metric.closedBall 0 r.1)
  have hc : Continuous (fun y : EVec d => ‖balanceIncrement u y‖) :=
    ((translateL2_continuous_norm u).1.sub continuous_const).norm
  have hB := (isCompact_closedBall (0 : EVec d) r.1).bddAbove_image hc.continuousOn
  have hmean : |ballMean r (sourceDensity u f lam)| ≤ S * (2 * ‖f - lam.1 • u‖) := by
    apply ballMean_abs_le
    intro y hy
    refine (global_source_abs_le u f lam y).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_csSup hB (Set.mem_image_of_mem _ (Metric.ball_subset_closedBall hy))
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (d : ℝ))]
  calc
    _ ≤ (2 / (d : ℝ)) * (S * (2 * ‖f - lam.1 • u‖)) :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = _ := by dsimp only [S]; ring

private theorem sourceCorrelation_sub_bound {d : ℕ} (v u : H1Pair d) (f : WholeL2 d)
    (lam : PosReal) (hv : ‖v.1‖ ≤ ‖f‖ / lam.1) (hu : ‖u.1‖ ≤ ‖f‖ / lam.1) (y : EVec d) :
    |sourceCorrelation lam f v y - sourceCorrelation lam f u y| ≤
      3 * ‖f‖ * ‖v.1 - u.1‖ := by
  have hv' : lam.1 * ‖v.1‖ ≤ ‖f‖ := by
    simpa only [mul_comm] using (le_div_iff₀ lam.2).mp hv
  have hu' : lam.1 * ‖u.1‖ ≤ ‖f‖ := by
    simpa only [mul_comm] using (le_div_iff₀ lam.2).mp hu
  have hload : ‖f - lam.1 • v.1‖ ≤ 2 * ‖f‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg lam.2.le]
    linarith only [hv']
  have he : sourceCorrelation lam f v y - sourceCorrelation lam f u y =
      inner ℝ (f - lam.1 • v.1) (balanceTranslate y (v.1 - u.1)) -
        inner ℝ (lam.1 • (v.1 - u.1)) (balanceTranslate y u.1) := by
    simp only [sourceCorrelation, map_sub, smul_sub, inner_sub_left, inner_sub_right]
    ring
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ‖f - lam.1 • v.1‖ * ‖v.1 - u.1‖ + (lam.1 * ‖u.1‖) * ‖v.1 - u.1‖ := by
      apply add_le_add
      · simpa only [LinearIsometry.norm_map] using
          norm_inner_le_norm (f - lam.1 • v.1) (balanceTranslate y (v.1 - u.1))
      · simpa only [LinearIsometry.norm_map, norm_smul, Real.norm_of_nonneg lam.2.le,
          mul_right_comm] using
          norm_inner_le_norm (lam.1 • (v.1 - u.1)) (balanceTranslate y u.1)
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hload, hu']) (norm_nonneg _)

private theorem sourceCorrelation_mean_sub_tendsto {d : ℕ} {w : PosReal → H1Pair d} {u : WholeL2 d}
    (hu : Tendsto (fun nu => (w nu).1) rightZero (𝓝 u)) (f : WholeL2 d) (lam : PosReal)
    (hw : ∀ nu, ‖(w nu).1‖ ≤ ‖f‖ / lam.1) (R : PosReal → PosReal) :
    Tendsto (fun nu => ballMean (R nu) (sourceCorrelation lam f (w nu)) -
      ballMean (R nu) (sourceCorrelation lam f (u, 0))) rightZero (𝓝 0) := by
  let : rightZero.NeBot := rightZero_neBot
  have hub : ‖u‖ ≤ ‖f‖ / lam.1 := le_of_tendsto hu.norm (.of_forall hw)
  apply squeeze_zero_norm (a := fun nu => 3 * ‖f‖ * ‖(w nu).1 - u‖)
  · intro nu
    have hi (z : H1Pair d) : IntegrableOn (sourceCorrelation lam f z)
        (Metric.ball 0 (R nu).1) :=
      ((sourceCorrelation_continuous lam f z).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EVec d) (R nu).1)).mono_set Metric.ball_subset_closedBall
    have hmean : ballMean (R nu) (sourceCorrelation lam f (w nu)) -
        ballMean (R nu) (sourceCorrelation lam f (u, 0)) =
        ballMean (R nu) (fun y => sourceCorrelation lam f (w nu) y -
          sourceCorrelation lam f (u, 0) y) := by
      simp only [ballMean, integral_sub (hi (w nu)) (hi (u, 0)), mul_sub]
    rw [Real.norm_eq_abs, hmean]
    exact ballMean_abs_le (R nu) _ _ fun y _ =>
      sourceCorrelation_sub_bound (w nu) (u, 0) f lam (hw nu) hub y
  simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (3 * ‖f‖)

private theorem global_molecular_tendsto {d : ℕ} (hd : 1 ≤ d) (lam : PosReal)
    (f : WholeL2 d) (w : PosReal → H1Pair d)
    (hb : ∀ nu, ‖(w nu).1‖ ≤ ‖f‖ / lam.1 ∧
      ‖(w nu).2‖ ≤ ‖f‖ / (2 * Real.sqrt lam.1 * Real.sqrt nu.1))
    (R : PosReal → PosReal)
    (hR : Tendsto (fun nu => Real.sqrt nu.1 / (R nu).1) rightZero (𝓝 0)) :
    Tendsto (fun nu => (4 * nu.1 / (R nu).1) * sphereMean (molecularPair (w nu) (R nu)))
      rightZero (𝓝 0) := by
  apply squeeze_zero_norm
  · intro nu
    simpa only [Real.norm_eq_abs] using molecular_term_bound hd nu lam (R nu) f (w nu)
      (hb nu).1 (hb nu).2
  simpa only [mul_zero] using hR.const_mul (4 * ‖f‖^2 / Real.rpow lam.1 (3 / 2))

/-- The fixed-radius and diagonal stationary flux limits for a sample of the selected family. -/
theorem yaglom_global_pointwise (res : Interfaces.Energyform.dissResolventStmt) {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d)
    (hviscous : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    {A : Set (ShellSequence d)} (hAreg : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAreg L)
    (k : A) (lam : PosReal) (f : WholeL2 d)
    (invariance : Interfaces.Invariance.dissInvarianceIiStmt)
    (dissipation : Interfaces.Scalar.dissipationIiStmt) (balance : twoPointBalanceStmt) :
    ∃ (u : WholeL2 d) (w : PosReal → H1Pair d) (Y : PosReal → PosReal → ℝ),
      HasPathGeneratorValue (L k) ⊤ u (lam.1 • u - f) ∧
      (∀ u' : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u' (lam.1 • u' - f) → u' = u) ∧
      (∀ nu, IsWholeSpaceWeakResolvent hg ⟨k.1, hAreg k.2⟩ nu lam.1 f (w nu)) ∧
      (∀ nu r, IsFluxLimit (fun x => -anchoredStream hg ⟨k.1, hAreg k.2⟩ x) nu lam f r (Y nu r)) ∧
      let D := totalDissipation u (lam.1 • u - f)
      Integrable (fun x => f x * u x) ∧ Integrable (fun x => u x * (lam.1 • u - f) x) ∧
      D = scalarProduct (⇑f) (⇑u) - lam.1 * ‖u‖^2 ∧
      Tendsto (fun nu => nu.1 * ‖(w nu).2‖^2) rightZero (𝓝 D) ∧
      (∃ Y0 : PosReal → ℝ, (∀ r, Tendsto (fun nu => Y nu r) rightZero (𝓝 (Y0 r))) ∧
        (∀ r : PosReal, Y0 r / r.1 = -(4 / (d : ℝ)) * D +
          (2 / (d : ℝ)) * ballMean r (sourceDensity u f lam)) ∧
        Tendsto (fun r => Y0 r / r.1) rightZero (𝓝 (-(4 / (d : ℝ)) * D))) ∧
      ∀ R : PosReal → PosReal, Tendsto R rightZero rightZero →
        Tendsto (fun nu => (R nu).1 / Real.sqrt nu.1) rightZero atTop →
        Tendsto (fun nu => Y nu (R nu) / (R nu).1) rightZero (𝓝 (-(4 / (d : ℝ)) * D)) := by
  obtain ⟨u, w, hgraph, hunique, _, hw, hu, hfu, huv, hD, henergy⟩ :=
    stationary_graph_resolvent res hd hg P viscous hviscous hAreg L hL k lam f invariance dissipation
  let j : OmegaReg d gamma := ⟨k.1, hAreg k.2⟩
  let D := totalDissipation u (lam.1 • u - f)
  have hneg : Gauge.negateOmegaReg (Gauge.negateOmegaReg j) = j := by
    apply Subtype.ext
    funext n
    apply ShellField.ext
    intro x
    simp only [Gauge.negateOmegaReg, ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  have hflux (nu : PosReal) : ∃ Z : PosReal → ℝ, ∀ r,
      IsFluxLimit (fun x => -anchoredStream hg j x) nu lam f r (Z r) ∧
        TranslatedBalance nu lam f (w nu) r (Z r) := by
    obtain ⟨z, Z, hz, _, hZ, _⟩ := (balance d hd gamma hg lam nu f (Gauge.negateOmegaReg j)).2.2
    rw [hneg] at hz
    have he := (hw nu).2 z hz
    exact ⟨Z, fun r => by simpa only [anchoredStream_negate hg j, he] using hZ r⟩
  choose Y hbalance using hflux
  let c : ℝ := -(4 / (d : ℝ)) * D
  let S (r : PosReal) := -(4 / (d : ℝ)) * ballMean r (sourceCorrelation lam f (u, 0))
  let Y0 (r : PosReal) := r.1 * S r
  have hY0 (r : PosReal) : Y0 r / r.1 = S r := by
    dsimp only [Y0]
    field_simp [r.2.ne']
  have hpair : inner ℝ (f - lam.1 • u) u = D := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      (balance_inner_ae (u := f) (v := u) .rfl .rfl).2]
    exact hD.symm
  have hs : Tendsto S rightZero (𝓝 c) := by
    have ht := (ballMean_tendsto_zero (sourceCorrelation_continuous lam f (u, 0))).const_mul
      (-(4 / (d : ℝ)))
    simpa only [S, c, sourceCorrelation, Prod.fst, translate_zero, hpair] using ht
  have hb (nu : PosReal) := resolvent_norm_bounds res hd hg j nu lam f (w nu) (hw nu).1
  have hnormalized (R : PosReal → PosReal)
      (hR : Tendsto (fun nu => Real.sqrt nu.1 / (R nu).1) rightZero (𝓝 0)) :
      Tendsto (fun nu => Y nu (R nu) / (R nu).1 - S (R nu)) rightZero (𝓝 0) := by
    have hdif := global_molecular_tendsto (by omega : 1 ≤ d) lam f w hb R hR
    have hsrc := (sourceCorrelation_mean_sub_tendsto hu f lam (fun nu => (hb nu).1) R).const_mul
      (4 / (d : ℝ))
    have h := hdif.sub hsrc
    simp only [mul_zero, sub_zero] at h
    apply h.congr
    intro nu
    rw [(hbalance nu (R nu)).2.2.2]
    dsimp only [S]
    ring
  refine ⟨u, w, Y, hgraph, hunique, fun nu => (hw nu).1,
    fun nu r => (hbalance nu r).1, hfu, huv, hD, henergy, ⟨Y0, ?_, ?_, ?_⟩, ?_⟩
  · intro r
    have hnu : Tendsto (Subtype.val : PosReal → ℝ) rightZero (𝓝 0) :=
      (tendsto_rightZero_iff (R := id)).mp tendsto_id
    have hR : Tendsto (fun nu : PosReal => Real.sqrt nu.1 / r.1) rightZero (𝓝 0) := by
      simpa only [Function.comp_apply, Real.sqrt_zero, zero_div] using
        ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hnu).div_const r.1
    have h := ((hnormalized (fun _ => r) hR).add_const (S r)).const_mul r.1
    rw [zero_add] at h
    apply h.congr
    intro nu
    rw [sub_add_cancel, mul_div_cancel₀ _ r.2.ne']
  · intro r
    rw [hY0]
    have he := (correlation_mean lam f (u, 0) r).2
    change ballMean r (sourceDensity u f lam) =
      2 * inner ℝ (f - lam.1 • u) u - 2 * ballMean r (sourceCorrelation lam f (u, 0)) at he
    rw [hpair] at he
    rw [he]
    dsimp only [S]
    ring
  · simp only [hY0]
    exact hs
  · intro R hR hratio
    have hinv : Tendsto (fun nu => Real.sqrt nu.1 / (R nu).1) rightZero (𝓝 0) := by
      simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hratio
    have h := (hnormalized R hinv).add (hs.comp hR)
    rw [zero_add] at h
    exact h.congr fun nu => sub_add_cancel _ _

end SpontaneousStochasticity.Deductions.Balance
