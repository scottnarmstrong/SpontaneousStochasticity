module

public import SpontaneousStochasticity.Statements.Defs.ShellLaw
public import SpontaneousStochasticity.Model.OmegaReg.Measurable
import Algsuperdiff.Section3.Cutoff.LawTransport
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # The regularity event has full probability

Apply the Gaussian tail to the unit-cube observables of a rescaled shell. An
overlapping grid of open cubes covers its rescaled observation ball, with the
same cardinality bound as in the paper. Pointwise bounds on the continuous
Hessian give the Lipschitz bound on the ball by the mean value inequality.
-/

public section

namespace SpontaneousStochasticity.Model
open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section3.Cutoff Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section5.Support MeasureTheory Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

noncomputable section

variable {d : ℕ}

private def omegaRegGridRadius (p : ℕ × ℤ) : ℕ := 2 ^ p.1 * 3 ^ p.2.natAbs

private abbrev OmegaRegGrid (d : ℕ) (p : ℕ × ℤ) :=
  Fin d → Fin (4 * omegaRegGridRadius p + 1)

private def omegaRegGridCenter {p : ℕ × ℤ} (z : OmegaRegGrid d p) : Vec d :=
  fun i => ((z i : ℕ) : ℝ) / 2 - (omegaRegGridRadius p : ℝ)

private theorem omegaReg_rescaled_ball {k : ℕ} {n : ℤ} {x : Vec d}
    (hx : vecNorm ((3 : ℝ) ^ n • x) < (2 : ℝ) ^ k) :
    ‖x‖ < (omegaRegGridRadius (k, n) : ℝ) := by
  have hn : -n ≤ (n.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs n
  have hz : ((3 : ℝ) ^ n)⁻¹ ≤ (3 : ℝ) ^ n.natAbs := by
    rw [← zpow_neg, ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hn
  rw [vecNorm_smul, abs_of_nonneg (by positivity)] at hx
  have hx' : vecNorm x < (2 : ℝ) ^ k * ((3 : ℝ) ^ n)⁻¹ :=
    (lt_div_iff₀' (by positivity)).2 hx
  have hR : (omegaRegGridRadius (k, n) : ℝ) = (2 : ℝ) ^ k * (3 : ℝ) ^ n.natAbs := by
    unfold omegaRegGridRadius
    push_cast
    rfl
  rw [hR]
  exact ((ShellField.norm_vec_le_vecNorm x).trans_lt hx').trans_le
    (mul_le_mul_of_nonneg_left hz (by positivity))

private theorem omegaReg_grid_covers {p : ℕ × ℤ} {x : Vec d}
    (hx : ‖x‖ < (omegaRegGridRadius p : ℝ)) :
    ∃ z : OmegaRegGrid d p, x - omegaRegGridCenter z ∈ openCubeSet (originCube d 0) := by
  let R : ℕ := omegaRegGridRadius p
  have hcoord (i : Fin d) : |x i| < (R : ℝ) :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans_lt hx
  have hpos (i : Fin d) : 0 ≤ 2 * x i + 2 * (R : ℝ) := by
    have h := (abs_lt.mp (hcoord i)).1
    linarith
  let z : OmegaRegGrid d p := fun i =>
    ⟨⌊2 * x i + 2 * (R : ℝ)⌋₊, (Nat.floor_lt (hpos i)).2 (by
      push_cast
      have h := (abs_lt.mp (hcoord i)).2
      linarith)⟩
  refine ⟨z, ?_⟩
  have hc : cubeCenter (originCube d 0) = (0 : Vec d) := by
    funext i
    simp [cubeCenter, originCube]
  rw [← ball_cubeCenter_eq_openCubeSet, Metric.mem_ball, hc, dist_zero_right, cubeRadius,
    cubeScaleFactor_originCube, zpow_zero, mul_one]
  apply (pi_norm_lt_iff (by norm_num)).2
  intro i
  have hLo := Nat.floor_le (hpos i)
  have hHi := Nat.lt_floor_add_one (2 * x i + 2 * (R : ℝ))
  change |x i - ((⌊2 * x i + 2 * (R : ℝ)⌋₊ : ℝ) / 2 - (R : ℝ))| < 1 / 2
  rw [abs_lt]
  constructor <;> linarith

private theorem omegaRegShellSize_le_j2 (j : ShellField d) {x : Vec d}
    (hx : x ∈ openCubeSet (originCube d 0)) :
    omegaRegShellSize j x ≤ ShellField.j2Observable d j := by
  have v := ShellField.unitCubeValueNorm_nonneg j
  have g : 0 ≤ Real.sqrt d * ShellField.unitCubeDerivNorm j :=
    mul_nonneg (Real.sqrt_nonneg _) (ShellField.unitCubeDerivNorm_nonneg j)
  have h : 0 ≤ (d : ℝ) * ShellField.unitCubeSecondDerivNorm j :=
    mul_nonneg (Nat.cast_nonneg _) (ShellField.unitCubeSecondDerivNorm_nonneg j)
  simp only [omegaRegShellSize, max_le_iff, ShellField.j2Observable]
  refine ⟨?_, ?_, ?_⟩
  · have hv := (norm_le_matrixOperatorNorm _).trans
      (ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm j ⟨x, hx⟩)
    linarith only [hv, g, h]
  · have hg := (norm_le_sqrt_dim_mul_matrixDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left (matrixDerivativeNorm_deriv_le_unitCubeDerivNorm j hx)
        (Real.sqrt_nonneg _))
    linarith only [hg, v, h]
  · have hh := (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans
      (mul_le_mul_of_nonneg_left (matrixSecondDerivativeNorm_secondDeriv_le_unitCubeSecondDerivNorm j hx)
        (Nat.cast_nonneg _))
    linarith only [hh, v, g]

private def omegaRegGridObservable (gamma : ℝ) {p : ℕ × ℤ}
    (z : OmegaRegGrid d p) (j : ShellSequence d) : ℝ :=
  ShellField.j2Observable d (ShellField.translate (omegaRegGridCenter z)
    (ShellField.triadicScale gamma (-p.2) (j p.2)))

private theorem omegaReg_grid_tail (M : ABKModel d) {p : ℕ × ℤ}
    (z : OmegaRegGrid d p) (t : ℝ) (ht : 1 ≤ t) :
    M.P.toMeasure {j | t < omegaRegGridObservable M.gamma z j} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2))) := by
  let a := omegaRegGridCenter z
  let F : ShellField d → ℝ := fun q =>
    ShellField.j2Observable d (ShellField.translate a (ShellField.triadicScale M.gamma (-p.2) q))
  have hF : Measurable F := (ShellField.j2Observable_measurable d).comp
    ((ShellField.measurable_translate a).comp (ShellField.measurable_triadicScale M.gamma (-p.2)))
  have he : (fun q => F (ShellField.triadicScale M.gamma p.2 q)) =
      ShellField.j2Observable d ∘ ShellField.translate a := by
    funext q
    dsimp only [F, Function.comp_apply]
    rw [omegaReg_triadicScale_add, neg_add_cancel, omegaReg_triadicScale_zero]
  have hmap := map_shellObservable_eq_zero_triadicScale M p.2 F hF
  rw [he, ← Measure.map_map (ShellField.j2Observable_measurable d)
    (ShellField.measurable_translate a), M.J1.stationary] at hmap
  change M.P.toMeasure ((fun j : ShellSequence d => F (j p.2)) ⁻¹' Ioi t) ≤ _
  have hg : Measurable (fun j : ShellSequence d => F (j p.2)) :=
    hF.comp (ShellField.measurable_shellCoordinate p.2)
  rw [← Measure.map_apply hg measurableSet_Ioi, hmap, ShellField.zeroShellLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map (ShellField.j2Observable_measurable d) ShellField.measurable_zeroShellMap,
    Measure.map_apply ((ShellField.j2Observable_measurable d).comp
      ShellField.measurable_zeroShellMap) measurableSet_Ioi]
  exact M.J2.gaussian_tail t ht

private def omegaRegTailLevel (d : ℕ) (p : ℕ × ℤ) : ℝ :=
  Real.sqrt ((2 * (d : ℝ) + 2) * (1 + (p.1 : ℝ) + p.2.natAbs))

private def omegaRegBadPair (d : ℕ) (gamma : ℝ) (p : ℕ × ℤ) : Set (ShellSequence d) :=
  ⋃ z : OmegaRegGrid d p, {j | omegaRegTailLevel d p < omegaRegGridObservable gamma z j}

private theorem omegaReg_grid_count (p : ℕ × ℤ) :
    (Fintype.card (OmegaRegGrid d p) : ℝ) ≤
      (5 * ((2 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2.natAbs)) ^ d := by
  have hR : (omegaRegGridRadius p : ℝ) = (2 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2.natAbs := by
    unfold omegaRegGridRadius
    push_cast
    rfl
  have h1 : (1 : ℝ) ≤ (omegaRegGridRadius p : ℝ) := by
    rw [hR]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  simp only [OmegaRegGrid, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← hR]
  gcongr
  linarith only [h1]

private theorem omegaReg_grid_gaussian (p : ℕ × ℤ) :
    (Fintype.card (OmegaRegGrid d p) : ℝ) * Real.exp (-(omegaRegTailLevel d p ^ 2)) ≤
      (5 : ℝ) ^ d * Real.exp (-(p.1 : ℝ) - p.2.natAbs) := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    convert Real.add_one_le_exp 2 using 1
    norm_num
  have h2 : (2 : ℝ) ≤ Real.exp 2 := (by norm_num : (2 : ℝ) ≤ 3).trans h3
  have hp : (2 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2.natAbs ≤
      Real.exp (2 * ((p.1 : ℝ) + p.2.natAbs)) := by
    rw [mul_add, Real.exp_add, mul_comm 2 (p.1 : ℝ), mul_comm 2 (p.2.natAbs : ℝ),
      Real.exp_nat_mul, Real.exp_nat_mul]
    gcongr
  have hsq : omegaRegTailLevel d p ^ 2 = (2 * (d : ℝ) + 2) *
      (1 + (p.1 : ℝ) + p.2.natAbs) := Real.sq_sqrt (by positivity)
  have hExp : 2 * ((p.1 : ℝ) + p.2.natAbs) * d -
      (2 * (d : ℝ) + 2) * (1 + (p.1 : ℝ) + p.2.natAbs) ≤ -(p.1 : ℝ) - p.2.natAbs := by
    linarith only [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) p.1,
      Nat.cast_nonneg (α := ℝ) p.2.natAbs]
  calc
    _ ≤ (5 * ((2 : ℝ) ^ p.1 * (3 : ℝ) ^ p.2.natAbs)) ^ d *
        Real.exp (-(omegaRegTailLevel d p ^ 2)) :=
      mul_le_mul_of_nonneg_right (omegaReg_grid_count p) (Real.exp_nonneg _)
    _ ≤ (5 * Real.exp (2 * ((p.1 : ℝ) + p.2.natAbs))) ^ d *
        Real.exp (-(omegaRegTailLevel d p ^ 2)) := by gcongr
    _ ≤ _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, hsq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        convert hExp using 1
        ring)) (by positivity)

private theorem omegaReg_badPair_measure (M : ABKModel d) (p : ℕ × ℤ) :
    M.P.toMeasure (omegaRegBadPair d M.gamma p) ≤
      ENNReal.ofReal ((5 : ℝ) ^ d * Real.exp (-(p.1 : ℝ) - p.2.natAbs)) := by
  have ht : 1 ≤ omegaRegTailLevel d p := by
    unfold omegaRegTailLevel
    apply Real.le_sqrt_of_sq_le
    have h₁ : 1 ≤ (2 * (d : ℝ) + 2) := by linarith only [Nat.cast_nonneg (α := ℝ) d]
    have h₂ : 1 ≤ (1 + (p.1 : ℝ) + p.2.natAbs) := by
      linarith only [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2.natAbs]
    rw [one_pow]
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  unfold omegaRegBadPair
  refine (measure_iUnion_le _).trans ?_
  refine (ENNReal.tsum_le_tsum fun z => omegaReg_grid_tail M z _ ht).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (omegaReg_grid_gaussian p)

private theorem omegaReg_summable_pair (d : ℕ) :
    Summable (fun p : ℕ × ℤ => (5 : ℝ) ^ d * Real.exp (-(p.1 : ℝ) - p.2.natAbs)) := by
  have hg : Summable (fun n : ℕ => Real.exp (-(n : ℝ))) := by
    have hg' := summable_geometric_of_norm_lt_one
      (show ‖Real.exp (-1)‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)];
                                    exact Real.exp_lt_one_iff.mpr (by norm_num))
    refine hg'.congr (fun n => ?_)
    rw [← Real.exp_nat_mul, mul_neg_one]
  have hi : Summable (fun n : ℤ => Real.exp (-(n.natAbs : ℝ))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using And.intro hg hg
  have hprod := hg.mul_of_nonneg hi (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  refine (hprod.mul_left ((5 : ℝ) ^ d)).congr (fun p => ?_)
  rw [sub_eq_add_neg, Real.exp_add]

private theorem omegaReg_grid_pointwise (gamma : ℝ) (j : ShellSequence d) (p : ℕ × ℤ)
    (x : Vec d) (hx : vecNorm ((3 : ℝ) ^ p.2 • x) < (2 : ℝ) ^ p.1) :
    ∃ z : OmegaRegGrid d p,
      omegaRegShellSize (ShellField.triadicScale gamma (-p.2) (j p.2)) x ≤
        omegaRegGridObservable gamma z j := by
  obtain ⟨z, hz⟩ := omegaReg_grid_covers (p := p) (omegaReg_rescaled_ball hx)
  let q := ShellField.triadicScale gamma (-p.2) (j p.2)
  let a := omegaRegGridCenter z
  refine ⟨z, ?_⟩
  have h := omegaRegShellSize_le_j2 (ShellField.translate a q) hz
  change omegaRegShellSize (ShellField.translate a q) (x - a) ≤ _ at h
  change omegaRegShellSize q x ≤ ShellField.j2Observable d (ShellField.translate a q)
  simpa only [omegaRegShellSize, ShellField.translate_apply, ShellField.translate_deriv,
    ShellField.translate_secondDeriv, sub_add_cancel] using h

private theorem omegaReg_gridObservable_nonneg (gamma : ℝ) (j : ShellSequence d) (p : ℕ × ℤ)
    (z : OmegaRegGrid d p) : 0 ≤ omegaRegGridObservable gamma z j :=
  ShellField.j2Observable_nonneg d _

private def omegaRegExceptionSum (gamma : ℝ) (j : ShellSequence d) (B : Finset (ℕ × ℤ)) : ℝ :=
  ∑ p ∈ B, ∑ z : OmegaRegGrid d p, omegaRegGridObservable gamma z j

private theorem omegaRegExceptionSum_nonneg (gamma : ℝ) (j : ShellSequence d) (B : Finset (ℕ × ℤ)) :
    0 ≤ omegaRegExceptionSum gamma j B :=
  Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun z _ =>
    omegaReg_gridObservable_nonneg gamma j p z

private theorem omegaReg_gridObservable_le_exceptionSum (gamma : ℝ) (j : ShellSequence d)
    {B : Finset (ℕ × ℤ)} {p : ℕ × ℤ} (hp : p ∈ B) (z : OmegaRegGrid d p) :
    omegaRegGridObservable gamma z j ≤ omegaRegExceptionSum gamma j B := by
  calc
    _ ≤ ∑ u : OmegaRegGrid d p, omegaRegGridObservable gamma u j :=
      Finset.single_le_sum (f := fun u => omegaRegGridObservable gamma u j)
        (fun u _ => omegaReg_gridObservable_nonneg gamma j p u) (Finset.mem_univ z)
    _ ≤ _ :=
      Finset.single_le_sum (f := fun p => ∑ u : OmegaRegGrid d p, omegaRegGridObservable gamma u j)
        (fun p _ => Finset.sum_nonneg fun u _ => omegaReg_gridObservable_nonneg gamma j p u) hp

private theorem omegaReg_mem_of_finite_exceptions (gamma : ℝ) (j : ShellSequence d)
    (B : Finset (ℕ × ℤ)) (hB : ∀ p, j ∈ omegaRegBadPair d gamma p → p ∈ B) :
    j ∈ OmegaReg d gamma := by
  let E := omegaRegExceptionSum gamma j B
  have hE : 0 ≤ E := omegaRegExceptionSum_nonneg gamma j B
  let C := Real.sqrt (2 * (d : ℝ) + 2) + E
  have hC : 0 ≤ C := add_nonneg (Real.sqrt_nonneg _) hE
  refine omegaReg_iff_normalized_bounds.2 ⟨C, hC, ?_⟩
  intro k n x hx
  let p : ℕ × ℤ := (k, n)
  obtain ⟨z, hz⟩ := omegaReg_grid_pointwise gamma j p x hx
  refine hz.trans ?_
  by_cases hb : j ∈ omegaRegBadPair d gamma p
  · have hbad : omegaRegGridObservable gamma z j ≤ E :=
      omegaReg_gridObservable_le_exceptionSum gamma j (hB p hb) z
    have hs : 1 ≤ Real.sqrt (1 + (k : ℝ) + n.natAbs) := by
      apply Real.le_sqrt_of_sq_le
      rw [one_pow]
      linarith only [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n.natAbs]
    exact hbad.trans ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans
      (le_mul_of_one_le_right hC hs))
  · have hgood : omegaRegGridObservable gamma z j ≤ omegaRegTailLevel d p := by
      apply le_of_not_gt
      intro h
      exact hb (mem_iUnion.mpr ⟨z, h⟩)
    have hfactor : omegaRegTailLevel d p =
        Real.sqrt (2 * (d : ℝ) + 2) * Real.sqrt (1 + (k : ℝ) + n.natAbs) :=
      Real.sqrt_mul (by positivity) _
    rw [hfactor] at hgood
    exact hgood.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) (Real.sqrt_nonneg _))

private theorem omegaReg_ae (M : ABKModel d) : ∀ᵐ j ∂M.P.toMeasure, j ∈ OmegaReg d M.gamma := by
  have hsum : ∑' p, M.P.toMeasure (omegaRegBadPair d M.gamma p) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (omegaReg_badPair_measure M)) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (omegaReg_summable_pair d)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_finite_setOfPred_mem hsum] with j hj
  exact omegaReg_mem_of_finite_exceptions M.gamma j hj.toFinset fun p hp =>
    hj.mem_toFinset.mpr hp

/-- The probability-one clause of the regularity event. -/
theorem omegaReg_measure_eq_one {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P) :
    P.toMeasure (OmegaReg d gamma) = 1 := by
  obtain ⟨hPrefix, j1, j2, j3, j4, _⟩ := hP
  let M : ABKModel d := ⟨1, zero_lt_one, gamma, P, hPrefix, j1, j2, j3, j4⟩
  exact (mem_ae_iff_prob_eq_one (omegaReg_measurableSet gamma)).1 (omegaReg_ae M)

end

end SpontaneousStochasticity.Model
