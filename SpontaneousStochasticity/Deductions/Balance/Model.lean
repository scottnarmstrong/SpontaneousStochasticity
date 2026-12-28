module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsWholeSpaceWeakResolvent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsFluxLimit
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsBalance
public import SpontaneousStochasticity.Statements.Defs.Yaglom.RightZero
import SpontaneousStochasticity.Yaglom.BalanceLimit.Approximation
import SpontaneousStochasticity.Deductions.Balance.Resolvent
public import SpontaneousStochasticity.Deductions.Balance.Printed
import SpontaneousStochasticity.Yaglom.SmoothScalar.Variational
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsSmoothResolvent
import SpontaneousStochasticity.Statements.Defs.Yaglom.StreamVelocity
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import Homogenization.CoarseGraining.ThetaEllipticity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import SpontaneousStochasticity.Energyform.WeakOperators
import Homogenization.Sobolev.H1.BasicLemmas
public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Yaglom.SmoothBalance.Autocorrelation
import SpontaneousStochasticity.Yaglom.SmoothBalance.RightHandSide
import SpontaneousStochasticity.Yaglom.Surface.Basic
import Mathlib.MeasureTheory.Group.Integral
public import SpontaneousStochasticity.Interfaces.Energyform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! The common flux limit, its balance, and its measurability on regular samples. -/

public section

namespace SpontaneousStochasticity.Deductions.Balance

open Yaglom

open Filter Homogenization MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

open CurrentResults TopologicalSpace

private theorem reflected_radial (w : H1Pair d) (r : PosReal) (e : UnitSphere d) :
    radialDensity w r e = 2 * molecularPair w r ⟨-e.1, by simp⟩ := by
  have hn : balanceDirection (-e.1) (balanceGrad w.2) =
      -balanceDirection e.1 (balanceGrad w.2) := by
    let D := (innerSL ℝ : EVec d →L[ℝ] EVec d →L[ℝ] ℝ).compLpL₂ 2
      (volume.restrict (univ : Set (Vec d)))
    change D (-e.1) (balanceGrad w.2) = -(D e.1 (balanceGrad w.2))
    rw [map_neg, neg_apply]
  rw [(balance_radial_pairing w r e).2, balance_direction_translate]
  change _ = 2 * inner ℝ (balanceDirection (-e.1) (balanceGrad w.2))
    (balanceIncrement w.1 (r.1 • -e.1))
  rw [hn, smul_neg, inner_neg_left, real_inner_comm (balanceIncrement _ _),
    balanceIncrement, balanceIncrement, inner_sub_left, inner_sub_left,
    LinearIsometry.inner_map_map, balance_translate_inner w.1 _ (r.1 • e.1)]
  ring

theorem molecular_mean (w : H1Pair d) (r : PosReal)
    (hi : Integrable (radialDensity w r) (directionMeasure d)) :
    Integrable (molecularPair w r) (directionMeasure d) ∧
    sphereMean (radialDensity w r) = 2 * sphereMean (molecularPair w r) := by
  have he : (fun e : UnitSphere d => radialDensity w r ⟨-e.1, by simp⟩) =
      fun e => 2 * molecularPair w r e := by
    funext e
    rw [reflected_radial]
    simp
  constructor
  · have hi' := measurePreserving_directionMeasure_antipodal.integrable_comp_of_integrable hi
    change Integrable (fun e : UnitSphere d => radialDensity w r ⟨-e.1, by simp⟩) _ at hi'
    rw [he] at hi'
    simpa only [← mul_assoc, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul]
      using hi'.const_mul (1 / 2 : ℝ)
  · rw [← sphereMean_antipodal (radialDensity w r), he]
    exact integral_const_mul _ _

private theorem source_expansion (lam : PosReal) (f : WholeL2 d) (w : H1Pair d) (y : EVec d) :
    sourceDensity w.1 f lam y = 2 * inner ℝ (f - lam.1 • w.1) w.1 -
      sourceCorrelation lam f w y - sourceCorrelation lam f w (-y) := by
  let g := f - lam.1 • w.1
  change scalarProduct _ (increment (⇑g) y) = 2 * inner ℝ g w.1 -
    inner ℝ g (balanceTranslate y w.1) - inner ℝ g (balanceTranslate (-y) w.1)
  rw [← (balance_inner_ae (balance_increment_ae w.1 y) (balance_increment_ae g y)).2,
    balanceIncrement, balanceIncrement, inner_sub_left, inner_sub_right, inner_sub_right w.1,
    LinearIsometry.inner_map_map, balance_translate_inner w.1 g y, real_inner_comm g w.1,
    real_inner_comm g (balanceTranslate y w.1), real_inner_comm g (balanceTranslate (-y) w.1)]
  ring

private theorem reflected_ball_integral (g : EVec d → ℝ) (r : PosReal) :
    (∫ y in Metric.ball 0 r.1, g (-y)) = ∫ y in Metric.ball 0 r.1, g y := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_neg_eq_self ((Metric.ball 0 r.1).indicator g)]
  apply integral_congr_ae
  exact .of_forall fun y => by simp [Set.indicator, Metric.mem_ball]

theorem correlation_mean (lam : PosReal) (f : WholeL2 d) (w : H1Pair d) (r : PosReal) :
    IntegrableOn (sourceCorrelation lam f w) (Metric.ball 0 r.1) ∧
    ballMean r (sourceDensity w.1 f lam) = 2 * inner ℝ (f - lam.1 • w.1) w.1 -
      2 * ballMean r (sourceCorrelation lam f w) := by
  let a := sourceCorrelation lam f w
  let b := 2 * inner ℝ (f - lam.1 • w.1) w.1
  let U := Metric.ball (0 : EVec d) r.1
  have hc : Continuous a :=
    continuous_const.inner (balance_translate_continuous.comp (Continuous.prodMk_left w.1))
  have hi {p : EVec d → ℝ} (hp : Continuous p) : IntegrableOn p U :=
    (hp.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hi₀ := hi (continuous_const (y := b))
  have hi₁ := hi hc
  have hi₂ : IntegrableOn (fun y => a (-y)) U := hi (hc.comp continuous_neg)
  refine ⟨hi₁, ?_⟩
  have he : sourceDensity w.1 f lam = fun y => b - a y - a (-y) :=
    funext (source_expansion lam f w)
  have hi₃ : IntegrableOn (fun y => b - a y) U := hi₀.sub hi₁
  rw [he, ballMean, ballMean, integral_sub hi₃ hi₂, integral_sub hi₀ hi₁,
    reflected_ball_integral, setIntegral_const, smul_eq_mul]
  have hV : 0 < (volume : Measure (EVec d)).real U := sepBall_volume_pos d r
  change (volume.real U)⁻¹ * (volume.real U * b - (∫ y in U, a y) - (∫ y in U, a y)) =
    b - 2 * ((volume.real U)⁻¹ * ∫ y in U, a y)
  field_simp
  ring

theorem source_at_zero {ν lam : PosReal} {f : WholeL2 d} {w : H1Pair d}
    (henergy : lam.1 * ‖w.1‖ ^ 2 + ν.1 * ‖w.2‖ ^ 2 = ∫ x, f x * w.1 x) :
    inner ℝ (f - lam.1 • w.1) w.1 = ν.1 * ‖w.2‖ ^ 2 := by
  have hp : inner ℝ f w.1 = ∫ x, f x * w.1 x :=
    (balance_inner_ae (u := f) (v := w.1) .rfl .rfl).2
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp, ← henergy]
  ring

private def smoothSolution (nu lam : PosReal) (f : WholeL2 d) (h : SmoothStream d) : H1Pair d :=
  (existsUnique_isSmoothResolvent h nu lam f).choose

private theorem smoothSolution_spec (nu lam : PosReal) (f : WholeL2 d) (h : SmoothStream d) :
    IsSmoothResolvent h nu lam f (smoothSolution nu lam f h) :=
  (existsUnique_isSmoothResolvent h nu lam f).choose_spec.1

private theorem weighted_norm_le (nu lam : PosReal) (w : H1Pair d) :
    min lam.1 nu.1 * ‖w‖^2 ≤ lam.1 * ‖w.1‖^2 + nu.1 * ‖w.2‖^2 := by
  rw [Prod.norm_def, max_def]
  split
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg lam.2.le (sq_nonneg _)))
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg nu.2.le (sq_nonneg _)))

private theorem norm_le_div_of_weighted_sq {m x C : ℝ} (hm : 0 < m) (hx : 0 ≤ x)
    (hC : 0 ≤ C) (h : m * x^2 ≤ C * x) : x ≤ C / m := by
  by_cases hzero : x = 0
  · rw [hzero]
    exact div_nonneg hC hm.le
  · apply (le_div_iff₀ hm).mpr
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hx (Ne.symm hzero))
    convert h using 1
    ring

private theorem smoothSolution_norm_le (nu lam : PosReal) (f : WholeL2 d) (h : SmoothStream d) :
    ‖smoothSolution nu lam f h‖ ≤ ‖f‖ / min lam.1 nu.1 := by
  let w := smoothSolution nu lam f h
  have he := (isSmoothResolvent_energy h nu lam f w (smoothSolution_spec nu lam f h)).2.1
  apply norm_le_div_of_weighted_sq (lt_min lam.2 nu.2) (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ _ := weighted_norm_le nu lam w
    _ = inner ℝ f w.1 := he.trans (smoothScalar_scalar_inner f w.1).symm
    _ ≤ ‖f‖ * ‖w.1‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖w‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)

private abbrev SupportedStream (K : Set (Vec d)) :=
  {h : SmoothStream d // tsupport h.1 ⊆ K}

private def restrictSmoothStream {K : Set (Vec d)} (h : SupportedStream K) : C(K, Mat d) :=
  ⟨fun x => h.1.1 x, h.1.2.1.continuous.comp continuous_subtype_val⟩

private theorem smoothSolution_dist_le {K : Set (Vec d)} [CompactSpace K]
    (nu lam : PosReal) (f : WholeL2 d) (h h' : SupportedStream K) :
    letI : PseudoMetricSpace C(K, Mat d) := ContinuousMap.instPseudoMetricSpace K (Mat d)
    dist (smoothSolution nu lam f h.1) (smoothSolution nu lam f h'.1) ≤
      ((d : ℝ) * ‖f‖ / (min lam.1 nu.1)^2) *
        dist (restrictSmoothStream h) (restrictSmoothStream h') := by
  let : PseudoMetricSpace C(K, Mat d) := ContinuousMap.instPseudoMetricSpace K (Mat d)
  let m := min lam.1 nu.1
  have hm : 0 < m := lt_min lam.2 nu.2
  let w := smoothSolution nu lam f h.1
  let w' := smoothSolution nu lam f h'.1
  let M := dist (restrictSmoothStream h) (restrictSmoothStream h')
  have hM : 0 ≤ M := dist_nonneg
  have hcoeff (x : Vec d) : ‖h.1.1 x - h'.1.1 x‖ ≤ M := by
    by_cases hx : x ∈ K
    · have hq := (ContinuousMap.dist_le hM).mp (le_refl M) ⟨x, hx⟩
      change dist (h.1.1 x) (h'.1.1 x) ≤ M at hq
      simpa only [dist_eq_norm] using hq
    · have h0 := image_eq_zero_of_notMem_tsupport (fun hz => hx (h.2 hz))
      have h0' := image_eq_zero_of_notMem_tsupport (fun hz => hx (h'.2 hz))
      rw [h0, h0', sub_zero, norm_zero]
      exact hM
  have hstab := isSmoothResolvent_elementwise_stability h.1 h'.1 nu lam f w w'
    (smoothSolution_spec nu lam f h.1) (smoothSolution_spec nu lam f h'.1) M hM hcoeff
  have hgrad : ‖w'.2‖ ≤ ‖f‖ / m :=
    (le_max_right _ _).trans (smoothSolution_norm_le nu lam f h'.1)
  have hc : 0 ≤ (d : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
  have hbound : m * ‖w - w'‖^2 ≤ ((d : ℝ) * M * (‖f‖ / m)) * ‖w - w'‖ := calc
    _ ≤ _ := weighted_norm_le nu lam (w - w')
    _ ≤ _ := hstab
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hgrad hc) (le_max_right _ _)
      (norm_nonneg _) (mul_nonneg hc (div_nonneg (norm_nonneg _) hm.le))
  have hl := norm_le_div_of_weighted_sq hm (norm_nonneg _) (by positivity) hbound
  rw [dist_eq_norm]
  change ‖w - w'‖ ≤ ((d : ℝ) * ‖f‖ / m^2) * M
  refine hl.trans_eq ?_
  ring

private theorem smoothSolution_continuous_extension {K : Set (Vec d)} [CompactSpace K]
    (nu lam : PosReal) (f : WholeL2 d) :
    ∃ S : closure (range (restrictSmoothStream (K := K))) → H1Pair d,
      Continuous S ∧ ∀ h : SupportedStream K,
        S ⟨restrictSmoothStream h, subset_closure (mem_range_self h)⟩ =
          smoothSolution nu lam f h.1 := by
  let : PseudoMetricSpace C(K, Mat d) := ContinuousMap.instPseudoMetricSpace K (Mat d)
  let R := range (restrictSmoothStream (K := K))
  let C := (d : ℝ) * ‖f‖ / (min lam.1 nu.1)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hex (p : R) : ∃! v, ∀ h : SupportedStream K,
      restrictSmoothStream h = p.1 → smoothSolution nu lam f h.1 = v := by
    obtain ⟨a, ha⟩ := p.2
    refine ⟨smoothSolution nu lam f a.1, fun b hb => dist_le_zero.mp ?_,
      fun v hv => (hv a ha).symm⟩
    have hh := smoothSolution_dist_le nu lam f b a
    rw [hb, ha, dist_self, mul_zero] at hh
    exact hh
  let G (p : R) : H1Pair d := (hex p).choose
  have hG (h : SupportedStream K) : G ⟨restrictSmoothStream h, mem_range_self h⟩ =
      smoothSolution nu lam f h.1 := ((hex _).choose_spec.1 h rfl).symm
  have hLip : LipschitzWith ⟨C, hC⟩ G := by
    apply LipschitzWith.of_dist_le_mul
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    rw [hG, hG]
    exact smoothSolution_dist_le nu lam f a b
  let e : R → closure R := inclusion subset_closure
  have he : IsUniformInducing e := (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hd : DenseRange e := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  refine ⟨(he.isDenseInducing hd).extend G,
    (uniformContinuous_uniformly_extend he hd hLip.uniformContinuous).continuous, fun h => ?_⟩
  exact (uniformly_extend_of_ind he hd hLip.uniformContinuous _).trans (hG h)

private theorem measurable_approximant_balance {A : Type*} [MeasurableSpace A]
    {K : Set (Vec d)} [CompactSpace K] (h : A → SupportedStream K)
    (hm : Measurable (fun j => restrictSmoothStream (h j))) (hd : 1 ≤ d) (nu lam : PosReal)
    (f : WholeL2 d) (r : PosReal) :
    Measurable (fun j => r.1 * translatedRhs nu lam f (smoothSolution nu lam f (h j).1) r) := by
  obtain ⟨S, hSc, hS⟩ := smoothSolution_continuous_extension (K := K) nu lam f
  have hc : Continuous (fun p => r.1 * translatedRhs nu lam f (S p) r) :=
    continuous_const.mul (Continuous.comp (translatedRhs_continuous hd nu lam f r) hSc)
  have he (j : A) : r.1 * translatedRhs nu lam f (S ⟨restrictSmoothStream (h j),
      subset_closure (mem_range_self (h j))⟩) r =
      r.1 * translatedRhs nu lam f (smoothSolution nu lam f (h j).1) r := by rw [hS]
  rw [← funext he]
  exact hc.measurable.comp hm.subtype_mk

private theorem smoothSolution_tendsto (res : Interfaces.Energyform.dissResolventStmt) {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (nu lam : PosReal)
    (f : WholeL2 d) (w : H1Pair d) (hw : IsWholeSpaceWeakResolvent hg j nu lam.1 f w)
    (h : ℕ → SmoothStream d) (hh : Approximates h (fun x => -anchoredStream hg j x)) :
    Tendsto (fun n => smoothSolution nu lam f (h n)) atTop (𝓝 w) := by
  obtain ⟨u, hu, ht⟩ := smoothResolvent_tendsto_of_approximates res hd hg j nu lam f w hw h hh
  exact ht.congr (fun n => ((existsUnique_isSmoothResolvent (h n) nu lam f).choose_spec.2
    (u n) (hu n)))

/-- The frozen increment identity is obtained from the translated identity on energy solutions. -/
theorem isBalance_of_translatedBalance (hd : 1 ≤ d) {ν lam : PosReal} {f : WholeL2 d}
    {w : H1Pair d} {r : PosReal} {Y : ℝ}
    (hw : HasWeakGradientOn univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (henergy : lam.1 * ‖w.1‖ ^ 2 + ν.1 * ‖w.2‖ ^ 2 = ∫ x, f x * w.1 x)
    (h : TranslatedBalance ν lam f w r Y) : IsBalance ν lam f w r Y := by
  obtain ⟨hi₁, hi₂, hi₃, hder, _⟩ := structureFunction_hasDerivAt hd w hw r
  have hc : Continuous (sourceDensity w.1 f lam) :=
    (balance_source_continuous f lam).comp (continuous_const.prodMk continuous_id)
  have hsrc : IntegrableOn (sourceDensity w.1 f lam) (Metric.ball 0 r.1) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  refine ⟨hi₁, hi₂, hi₃, balance_source_pairing w.1 f lam, hsrc, hder, ?_⟩
  have hm := (molecular_mean w r hi₃).2
  have hc := (correlation_mean lam f w r).2
  change Y / r.1 = (2 * ν.1 / r.1) * sphereMean (radialDensity w r) -
    (4 / (d : ℝ)) * (ν.1 * ‖w.2‖ ^ 2) + (2 / (d : ℝ)) * ballMean r (sourceDensity w.1 f lam)
  rw [h.2.2, hm, hc, source_at_zero henergy]
  ring

/-- All smooth approximations define the same measurable flux and yield the fixed-viscosity balance. -/
theorem modelFlux_translated (smooth : smoothBalanceStmt) (res : Interfaces.Energyform.dissResolventStmt) {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (nu lam : PosReal) (f : WholeL2 d) :
    ∃ Y : OmegaReg d gamma → PosReal → ℝ,
      (∀ r, Measurable (fun j => Y j r)) ∧
      ∀ j : OmegaReg d gamma, ∃! w : H1Pair d,
        IsWholeSpaceWeakResolvent hg j nu lam.1 f w ∧
        let k := fun x => -anchoredStream hg j x
        (∀ h : ℕ → SmoothStream d, Approximates h k →
          ∃ wSeq : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (wSeq n)) ∧
            Tendsto wSeq atTop (𝓝 w)) ∧
        (∀ r, IsFluxLimit k nu lam f r (Y j r) ∧ TranslatedBalance nu lam f w r (Y j r)) ∧
        Tendsto (fun r : PosReal => Y j r / r.1) rightZero (𝓝 0) := by
  have hd' : 1 ≤ d := by omega
  have hex (j : OmegaReg d gamma) : ∃! w : H1Pair d, IsWholeSpaceWeakResolvent hg j nu lam.1 f w :=
    res.1 d hd gamma hg j nu lam.1 lam.2 f
  let w (j : OmegaReg d gamma) := (hex j).choose
  have hw (j : OmegaReg d gamma) := (hex j).choose_spec.1
  let Y (j : OmegaReg d gamma) (r : PosReal) := r.1 * translatedRhs nu lam f (w j) r
  obtain ⟨h, K, hK, hsupp, hlocal, hm⟩ := exists_measurable_smoothStream_approximation (d := d) hg
  refine ⟨Y, fun r => ?_, fun j => ⟨w j, ⟨hw j, ?_⟩, fun v hv => (hex j).choose_spec.2 v hv.1⟩⟩
  · apply measurable_of_tendsto_metrizable
      (f := fun n j => r.1 * translatedRhs nu lam f (smoothSolution nu lam f (h n j)) r)
    · intro n
      let : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK n)
      exact measurable_approximant_balance (fun j => ⟨h n j, hsupp n j⟩) (hm n) hd' nu lam f r
    · apply tendsto_pi_nhds.mpr
      intro j
      exact ((translatedRhs_continuous hd' nu lam f r).continuousAt.tendsto.comp
        (smoothSolution_tendsto res hd hg j nu lam f (w j) (hw j) (fun n => h n j) (hlocal j))).const_mul r.1
  · refine ⟨smoothResolvent_tendsto_of_approximates res hd hg j nu lam f (w j) (hw j), fun r => ?_, ?_⟩
    · refine ⟨⟨⟨fun n => h n j, hlocal j⟩, fun g hg' => ?_⟩,
        translatedBalance_rhs hd' nu lam f (w j) r⟩
      let u n := smoothSolution nu lam f (g n)
      have hu n := smoothSolution_spec nu lam f (g n)
      refine ⟨u, hu, ?_⟩
      have ht := ((translatedRhs_continuous hd' nu lam f r).continuousAt.tendsto.comp
        (smoothSolution_tendsto res hd hg j nu lam f (w j) (hw j) g hg')).const_mul r.1
      refine ht.congr fun n => ?_
      have hb := (smooth d hd (g n) nu lam f (u n) (hu n) r).2.2
      have he : smoothFlux (g n) (u n).1 r / r.1 = translatedRhs nu lam f (u n) r := hb.2.2
      exact (mul_comm _ _).trans ((eq_div_iff r.2.ne').mp he.symm)
    · have he := res.2.2 d hd gamma hg j nu lam.1 lam.2 f (w j) (hw j)
      exact (translatedRhs_tendsto hd' nu lam f (w j) (hw j).1 (source_at_zero he)).congr
        (fun r => (mul_div_cancel_left₀ _ r.2.ne').symm)

/-- All smooth approximations define the same measurable flux and yield the fixed-viscosity balance. -/
theorem modelFlux_balance (smooth : smoothBalanceStmt) (res : Interfaces.Energyform.dissResolventStmt) {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (nu lam : PosReal) (f : WholeL2 d) :
    ∃ Y : OmegaReg d gamma → PosReal → ℝ,
      (∀ r, Measurable (fun j => Y j r)) ∧
      ∀ j : OmegaReg d gamma, ∃! w : H1Pair d,
        IsWholeSpaceWeakResolvent hg j nu lam.1 f w ∧
        let k := fun x => -anchoredStream hg j x
        (∀ h : ℕ → SmoothStream d, Approximates h k →
          ∃ wSeq : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (wSeq n)) ∧
            Tendsto wSeq atTop (𝓝 w)) ∧
        (∀ r, IsFluxLimit k nu lam f r (Y j r) ∧ IsBalance nu lam f w r (Y j r)) ∧
        Tendsto (fun r : PosReal => Y j r / r.1) rightZero (𝓝 0) := by
  obtain ⟨Y, hm, hY⟩ := modelFlux_translated smooth res hd hg nu lam f
  refine ⟨Y, hm, fun j => ?_⟩
  obtain ⟨w, ⟨hw, hconv, hflux, hsmall⟩, _⟩ := hY j
  have he := res.2.2 d hd gamma hg j nu lam.1 lam.2 f w hw
  refine ⟨w, ⟨hw, hconv, fun r => ⟨(hflux r).1, ?_⟩, hsmall⟩,
    fun v hv => (res.1 d hd gamma hg j nu lam.1 lam.2 f).unique hv.1 hw⟩
  exact isBalance_of_translatedBalance (by omega) hw.1 he (hflux r).2

end

end SpontaneousStochasticity.Deductions.Balance
