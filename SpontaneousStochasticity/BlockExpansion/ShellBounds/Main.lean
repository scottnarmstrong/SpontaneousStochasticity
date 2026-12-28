module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
import SpontaneousStochasticity.Blocks.BlockMoments
import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.LocalBlock.GaugeComparison
import SpontaneousStochasticity.LocalBlock.UpperGrid
import Algsuperdiff.Section3.Provider.BadEvents.IncrementGaugeTwoIndex
import Algsuperdiff.Section5.Support.EssentialSupremum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Moments of the shells above a cutoff

We use a single overlapping lattice cover for the values and the two
derivatives. The lattice spacing and the derivative weights stay at the
cutoff scale even when the observation cube is arbitrarily small.
-/

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section5.Support Interfaces.Blocksetup
open scoped ENNReal Matrix.Norms.Elementwise

namespace ShellBounds

variable {d : ℕ}

private theorem isOpen_cube (z : Vec d) (j : ℤ) : IsOpen (cube z j) := by
  rw [cube, Classical.openCube_eq_supBall z (by positivity)]
  exact Metric.isOpen_ball

/-- On an open set the spatial essential supremum of a continuous
observable is measurable in the sample by separability. -/
private theorem measurable_spatialSup {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (Vec d)} (hU : IsOpen U) {F : Ω → Vec d → ℝ}
    (hc : ∀ ω, Continuous (F ω)) (hm : ∀ x, Measurable fun ω => F ω x) :
    Measurable fun ω => eLpNorm (F ω) ∞ (volume.restrict U) := by
  let G (x : U) (ω : Ω) := ENNReal.ofReal ‖F ω x.1‖
  have he : (fun ω => eLpNorm (F ω) ∞ (volume.restrict U)) = ⨆ x, G x := by
    funext ω
    rw [eLpNorm_top_restrict_eq_supNormOn hU (hc ω).continuousOn]
    simp only [iSup_apply, G, iSup_subtype, supNormOn]
  rw [he]
  refine measurable_iSup_of_lowerSemicontinuous (fun x => (hm x.1).norm.ennreal_ofReal) ?_
  intro ω
  exact (ENNReal.continuous_ofReal.comp
    ((hc ω).norm.comp continuous_subtype_val)).lowerSemicontinuous

private theorem measurable_gauge (m : ℤ) {U : Set (Vec d)} (hU : IsOpen U) :
    Measurable fun f : ShellField d => forcingHolderGauge m 1 U f := by
  have h₁ (f : ShellField d) : fderiv ℝ f = f.deriv :=
    funext fun x => (f.hasFDerivAt x).fderiv
  have h₂ (f : ShellField d) : fderiv ℝ (fderiv ℝ f) = f.secondDeriv := by
    rw [h₁]
    exact funext fun x => (f.deriv_hasFDerivAt x).fderiv
  unfold forcingHolderGauge
  refine measurable_const.mul ((measurable_const.mul (measurable_spatialSup hU ?_ ?_)).add
    (measurable_const.mul (measurable_spatialSup hU ?_ ?_)))
  · exact fun f => ShellField.matrixDerivativeNorm_continuous.comp
      (f.contDiff_two.continuous_fderiv (by norm_num))
  · intro x
    have e : (fun f : ShellField d => ShellField.matrixDerivativeNorm (fderiv ℝ f x)) =
        (fun f : ShellField d => ShellField.matrixDerivativeNorm (f.deriv x)) :=
      funext fun f => congrArg _ (congrFun (h₁ f) x)
    rw [e]
    exact (ShellField.matrixDerivativeNorm_continuous.comp
      (ShellField.continuous_eval_deriv x)).measurable
  · exact fun f => ShellField.matrixSecondDerivativeNorm_continuous.comp
      ((f.contDiff_two.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  · intro x
    have e : (fun f : ShellField d =>
        ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ f) x)) =
        (fun f : ShellField d => ShellField.matrixSecondDerivativeNorm (f.secondDeriv x)) :=
      funext fun f => congrArg _ (congrFun (h₂ f) x)
    rw [e]
    exact (ShellField.matrixSecondDerivativeNorm_continuous.comp
      (ShellField.continuous_eval_secondDeriv x)).measurable

private theorem measurable_value (U : Set (Vec d)) (hU : IsOpen U) :
    Measurable fun f : ShellField d =>
      eLpNorm (fun x => matrixOperatorNorm (f x)) ∞ (volume.restrict U) :=
  measurable_spatialSup hU
    (fun f => ShellField.continuous_matrixOperatorNorm.comp f.contDiff_two.continuous)
    (fun x => ShellField.continuous_matrixOperatorNorm.measurable.comp
      (ShellField.measurable_eval x))

/-- The lattice of spacing 3^m gives overlapping open windows of side
3^(m+1). The largest observation cube has 243 lattice spacings per side. -/
private theorem window_cover {m j : ℤ} (hj : j ≤ m + 5) (z : Vec d) :
    ∃ y : (Fin d → ℤ) → Vec d, ∀ x ∈ cube z j,
      ∃ l ∈ LocalBlock.localBlock_parentGrid d 121, x ∈ cube (y l) (m + 1) := by
  let a := (3 : ℝ) ^ m
  have ha : 0 < a := by unfold a; positivity
  let v (l : Fin d → ℤ) : Vec d := a • fun i => (l i : ℝ)
  refine ⟨fun l => z + v l, ?_⟩
  intro x hx
  have hside : (3 : ℝ) ^ j ≤ (2 * (↑(121 : ℕ) : ℝ) + 1) * a := by
    refine (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj).trans_eq ?_
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
    norm_num [a]
  have hx' : x - z ∈ openCube (0 : Vec d) ((2 * (↑(121 : ℕ) : ℝ) + 1) * a) := by
    rw [cube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball,
      dist_eq_norm] at hx
    rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right]
    exact hx.trans_le (div_le_div_of_nonneg_right hside (by norm_num))
  obtain ⟨l, hl, hxl⟩ := LocalBlock.localBlock_upperCenters_cover 121 ha (x - z) hx'
  refine ⟨l, hl, ?_⟩
  rw [cube, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]
  intro i _
  have hi := hxl i (Set.mem_univ _)
  change v l i - 3 * a / 2 < x i - z i ∧ x i - z i < v l i + 3 * a / 2 at hi
  change z i + v l i - 3 * a / 2 < x i ∧ x i < z i + v l i + 3 * a / 2
  constructor <;> linarith only [hi.1, hi.2]

variable {ι : Type*} {s : Finset ι} {U : Set (Vec d)} {y : ι → Vec d} {r : ℤ}

private theorem spatialSup_le_sum (hU : IsOpen U)
    (hcover : ∀ x ∈ U, ∃ i ∈ s, x ∈ cube (y i) r)
    {f : Vec d → ℝ} (hf : Continuous f) :
    eLpNorm f ∞ (volume.restrict U) ≤
      ∑ i ∈ s, eLpNorm f ∞ (volume.restrict (cube (y i) r)) := by
  rw [eLpNorm_top_restrict_eq_supNormOn hU hf.continuousOn]
  apply supNormOn_le_iff.mpr
  intro x hx
  obtain ⟨i, hi, hxi⟩ := hcover x hx
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hi)
  rw [eLpNorm_top_restrict_eq_supNormOn (isOpen_cube _ _) hf.continuousOn]
  exact le_supNormOn hxi

private theorem moment_of_cover {P : ProbabilityMeasure (ShellSequence d)}
    {p C : ℝ} (hp : 1 ≤ p) {X : ShellSequence d → ℝ≥0∞}
    (hX : Measurable X) (Y : ι → ShellSequence d → ℝ)
    (hXY : ∀ ω, X ω ≤ ∑ i ∈ s, ENNReal.ofReal (Y i ω))
    (hY : ∀ i ∈ s, Moment P p C (Y i)) :
    Moment P p (s.card * C) X := by
  let Z (i : ι) (ω : ShellSequence d) := ‖Y i ω‖ₑ
  unfold Moment at *
  calc
    _ ≤ eLpNorm (∑ i ∈ s, Z i) (ENNReal.ofReal p) P.toMeasure := by
      apply eLpNorm_mono_enorm hX.aestronglyMeasurable
      intro ω
      rw [enorm_eq_self, enorm_eq_self, Finset.sum_apply]
      refine (hXY ω).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ ∑ i ∈ s, eLpNorm (Z i) (ENNReal.ofReal p) P.toMeasure :=
      eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)
    _ ≤ ∑ _i ∈ s, ENNReal.ofReal C := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := hY i hi
      have hm := aestronglyMeasurable_of_eLpNorm_ne_top (h.trans_lt ENNReal.ofReal_lt_top).ne
      exact (eLpNorm_enorm (Y i) hm).trans_le h
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp

private theorem gauge_le_sum (hU : IsOpen U) {m : ℤ}
    (hcover : ∀ x ∈ U, ∃ i ∈ s, x ∈ cube (y i) (m + 1))
    (f : Vec d → Mat d) (hf : ContDiff ℝ 2 f) :
    forcingHolderGauge m 1 U f ≤
      ∑ i ∈ s, ENNReal.ofReal (Blocks.blockDerivativeSize (m + 1) (y i) f) := by
  let F (x : Vec d) := ShellField.matrixDerivativeNorm (fderiv ℝ f x)
  let G (x : Vec d) := ShellField.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ f) x)
  have hc : Continuous F :=
    ShellField.matrixDerivativeNorm_continuous.comp (hf.continuous_fderiv (by norm_num))
  have hd : Continuous G := ShellField.matrixSecondDerivativeNorm_continuous.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  calc
    _ ≤ ∑ i ∈ s, forcingHolderGauge m 1 (cube (y i) (m + 1)) f := by
      simp only [forcingHolderGauge, inv_one, ENNReal.ofReal_one, one_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_right (spatialSup_le_sum hU hcover hc) _)
        (mul_le_mul_right (spatialSup_le_sum hU hcover hd) _)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [inv_one, one_smul] using
        LocalBlock.localBlock_forcingGauge_le_derivativeSize f hf m (m + 1) (by omega)
          (y i) zero_lt_one

private theorem value_le_sum (hU : IsOpen U)
    (hcover : ∀ x ∈ U, ∃ i ∈ s, x ∈ cube (y i) r)
    (f : Vec d → Mat d) (hf : Continuous f) :
    eLpNorm (fun x => matrixOperatorNorm (f x)) ∞ (volume.restrict U) ≤
      ∑ i ∈ s, ENNReal.ofReal (Blocks.skewSupNorm (cube (y i) r) f) := by
  have hc := ShellField.continuous_matrixOperatorNorm.comp hf
  refine (spatialSup_le_sum hU hcover hc).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [eLpNorm_top_restrict_eq_supNormOn (isOpen_cube _ _) hc.continuousOn]
  apply supNormOn_le_iff.mpr
  intro x hx
  have hk : IsCompact (closure (cube (y i) r)) := by
    rw [cube, Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
    exact isCompact_closedBall _ _
  have hb : BddAbove (Set.range fun w : cube (y i) r => matrixOperatorNorm (f w.1)) := by
    refine (hk.image hc).bddAbove.mono ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨w.1, subset_closure w.2, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (matrixOperatorNorm_nonneg _)]
  exact le_ciSup hb ⟨x, hx⟩

private theorem increment_regularity {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (hU : IsOpen U) :
    (∀ ω, ContDiff ℝ 2 (increment hP ν m h ω)) ∧
    Measurable (derivativeSize hP ν m h U) ∧
    Measurable (fun ω => eLpNorm (fun x => matrixOperatorNorm (increment hP ν m h ω x))
      ∞ (volume.restrict U)) := by
  let J (ω : ShellSequence d) := ShellField.scale (effectiveDiffusivity P hP m ν : ℝ)⁻¹
    (shellIncrement ω (m + 0) (m + h))
  have hJ : Measurable J :=
    (ShellField.continuous_scale _).measurable.comp
      (Algsuperdiff.Section3.Provider.BadEvents.measurable_shellIncrement _ _)
  have he : increment hP ν m h = fun ω => (J ω : Vec d → Mat d) :=
    funext (Blocks.normalizedUpperBlock_eq_shellField P hP ν m h 0)
  unfold derivativeSize
  rw [he]
  exact ⟨fun ω => (J ω).contDiff_two, (measurable_gauge m hU).comp hJ,
    (measurable_value U hU).comp hJ⟩

end ShellBounds

open ShellBounds

/-- Lemma 4.5. On every cube up to five scales above the cutoff,
the normalized derivative moment is uniform in the number of new shells.
The value moment grows at most as the square root of that number. -/
public theorem shellMoments : shellMomentsStmt := by
  intro d cstar _ hcstar
  obtain ⟨γ₀, C, hγ₀, h32, hC, hbound⟩ :=
    Blocks.normalized_upperBlock_moments d cstar hcstar
  let s := LocalBlock.localBlock_parentGrid d 121
  have hs : 0 < (s.card : ℝ) := by
    unfold s
    rw [LocalBlock.localBlock_card_parentGrid]
    positivity
  refine ⟨s.card * (3 * C), γ₀, by positivity, hγ₀, h32, ?_⟩
  intro γ hγ hsmall P hP ν p hp m h j hh hcap hj z
  have htile (w : Vec d) :=
    hbound γ hγ hsmall P hP ν m p hp 0 h (m + 1) (m + 1)
      le_rfl (by omega) hcap (by omega) (by omega) w w
  obtain ⟨y, hcover⟩ := window_cover hj z
  have hU := isOpen_cube z j
  obtain ⟨hreg, hD, hV⟩ := increment_regularity hP ν m h hU
  constructor
  · rw [mul_assoc]
    refine moment_of_cover (s := s) hp hD
      (fun i ω => Blocks.blockDerivativeSize (m + 1) (y i) (increment hP ν m h ω))
      (fun ω => gauge_le_sum hU hcover _ (hreg ω)) ?_
    intro i _
    have hb := (htile (y i)).1
    rw [show m + 1 - m - 0 = 1 by omega, zpow_one, mul_comm _ (3 : ℝ), ← mul_assoc] at hb
    exact hb
  · rw [mul_assoc]
    refine moment_of_cover (s := s) hp hV
      (fun i ω => Blocks.skewSupNorm (cube (y i) (m + 1)) (increment hP ν m h ω))
      (fun ω => value_le_sum hU hcover _ (hreg ω).continuous) ?_
    intro i _
    have hb := (htile (y i)).2
    rw [Int.cast_zero, sub_zero] at hb
    exact hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC.le (by norm_num : (1 : ℝ) ≤ 3)) (Real.sqrt_nonneg _)))

end SpontaneousStochasticity.BlockExpansion
