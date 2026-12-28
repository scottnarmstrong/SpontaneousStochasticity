module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Analysis.Calculus.MeanValue

/-! # Bounds for the divergence of the zero shell -/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Gauss
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open scoped ENNReal Matrix.Norms.Elementwise

noncomputable section

variable {d : ℕ}

private theorem basis_norm_le (i : Fin d) : ‖basisVec i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro k
  by_cases h : k = i <;> simp [basisVec, h]

private theorem contract_norm (D : ShellField.MatrixDerivative d) :
    ‖(fun i => ∑ k : Fin d, D (basisVec k) k i : Vec d)‖ ≤ (d : ℝ) * ‖D‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  calc
    _ ≤ ∑ k : Fin d, ‖D (basisVec k) k i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖D‖ := Finset.sum_le_sum fun k _ =>
      (Matrix.norm_entry_le_entrywise_sup_norm _).trans
        ((D.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (basis_norm_le k)))
    _ = _ := by simp

/-- The drift is continuous, since it is a finite contraction of the continuous first derivative. -/
theorem continuous_drift (j : ShellSequence d) : Continuous (drift j) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun k _ =>
    ((j 0).deriv.continuous.clm_apply continuous_const).matrix_elem k i

/-- Supremum bounds on the first two matrix derivatives imply a uniform size
and a Lipschitz bound for the drift on a convex region. -/
theorem drift_bounds_of_derivatives (j : ShellSequence d) {Q : Set (Vec d)} (hQ : Convex ℝ Q)
    {T : ℝ} (h1 : ∀ x ∈ Q, ‖(j 0).deriv x‖ ≤ T)
    (h2 : ∀ x ∈ Q, ‖(j 0).secondDeriv x‖ ≤ T) :
    (∀ x ∈ Q, ‖drift j x‖ ≤ (d : ℝ) * T) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, ‖drift j x - drift j y‖ ≤ (d : ℝ) * T * ‖x - y‖ := by
  refine ⟨fun x hx => (contract_norm ((j 0).deriv x)).trans
    (mul_le_mul_of_nonneg_left (h1 x hx) (Nat.cast_nonneg _)), ?_⟩
  intro x hx y hy
  have hdiff : ‖(j 0).deriv x - (j 0).deriv y‖ ≤ T * ‖x - y‖ :=
    hQ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => ((j 0).deriv_hasFDerivAt z).hasFDerivWithinAt) h2 hy hx
  have heq : drift j x - drift j y =
      fun i => ∑ k : Fin d, ((j 0).deriv x - (j 0).deriv y) (basisVec k) k i := by
    funext i
    simp only [drift, Pi.sub_apply, sub_apply, Matrix.sub_apply, Finset.sum_sub_distrib]
  rw [heq]
  exact (contract_norm _).trans (by rw [mul_assoc]; gcongr)

private abbrev Grid (d R : ℕ) := Fin d → Fin (4 * R + 1)

private def gridCenter {R : ℕ} (a : Grid d R) : Vec d :=
  fun i => (a i : ℝ) / 2 - R

private theorem grid_covers {R : ℕ} {x : Vec d} (hx : ‖x‖ < (R : ℝ)) :
    ∃ a : Grid d R, x - gridCenter a ∈ openCubeSet (originCube d 0) := by
  have hc (i : Fin d) : |x i| < (R : ℝ) :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans_lt hx
  have hp (i : Fin d) : 0 ≤ 2 * x i + 2 * (R : ℝ) := by linarith [(abs_lt.mp (hc i)).1]
  let a : Grid d R := fun i => ⟨⌊2 * x i + 2 * (R : ℝ)⌋₊,
    (Nat.floor_lt (hp i)).2 (by push_cast; linarith [(abs_lt.mp (hc i)).2])⟩
  refine ⟨a, ?_⟩
  have hz : cubeCenter (originCube d 0) = (0 : Vec d) := by
    funext i
    simp [cubeCenter, originCube]
  rw [← ball_cubeCenter_eq_openCubeSet, Metric.mem_ball, hz, dist_zero_right, cubeRadius,
    cubeScaleFactor_originCube, zpow_zero, mul_one]
  apply (pi_norm_lt_iff (by norm_num)).2
  intro i
  have hlo := Nat.floor_le (hp i)
  have hhi := Nat.lt_floor_add_one (2 * x i + 2 * (R : ℝ))
  change |x i - ((⌊2 * x i + 2 * (R : ℝ)⌋₊ : ℝ) / 2 - (R : ℝ))| < 1 / 2
  rw [abs_lt]
  constructor <;> linarith

private theorem derivative_bounds_on_grid (j : ShellSequence d) {R : ℕ} {T : ℝ}
    (h : ∀ a : Grid d R, ShellField.j2Observable d (ShellField.translate (gridCenter a) (j 0)) ≤ T)
    {x : Vec d} (hx : ‖x‖ < (R : ℝ)) : ‖(j 0).deriv x‖ ≤ T ∧ ‖(j 0).secondDeriv x‖ ≤ T := by
  obtain ⟨a, ha⟩ := grid_covers hx
  let k := ShellField.translate (gridCenter a) (j 0)
  have hfirst := (norm_le_sqrt_dim_mul_matrixDerivativeNorm (k.deriv (x - gridCenter a))).trans
    (mul_le_mul_of_nonneg_left (matrixDerivativeNorm_deriv_le_unitCubeDerivNorm k ha) (Real.sqrt_nonneg _))
  have hsecond := (norm_le_dim_mul_matrixSecondDerivativeNorm (k.secondDeriv (x - gridCenter a))).trans
    (mul_le_mul_of_nonneg_left (matrixSecondDerivativeNorm_secondDeriv_le_unitCubeSecondDerivNorm k ha)
      (Nat.cast_nonneg _))
  have hB := h a
  change ShellField.j2Observable d k ≤ T at hB
  unfold ShellField.j2Observable at hB
  have hv := ShellField.unitCubeValueNorm_nonneg k
  have hg := mul_nonneg (Real.sqrt_nonneg (d : ℝ)) (ShellField.unitCubeDerivNorm_nonneg k)
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (ShellField.unitCubeSecondDerivNorm_nonneg k)
  have h1 : ‖k.deriv (x - gridCenter a)‖ ≤ T := by linarith
  have h2 : ‖k.secondDeriv (x - gridCenter a)‖ ≤ T := by linarith
  simpa only [k, ShellField.translate_deriv, ShellField.translate_secondDeriv, sub_add_cancel] using And.intro h1 h2

/-- On a logarithmic cube the size and Lipschitz bounds of the drift are of
order the square root of the logarithmic scale, except on an event of order
four in the disorder parameter. -/
theorem drift_event (d : ℕ) {γ cstar : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
    (l : ℝ) (hl : 0 < l) (hl' : l < 3 * gaussianLogScale γ) :
    ∃ E : Set (ShellSequence d), MeasurableSet E ∧
      P.toMeasure Eᶜ ≤ ENNReal.ofReal ((17 : ℝ) ^ d * γ ^ 4) ∧
      ∀ j ∈ E, (∀ x ∈ openCube (0 : Vec d) l,
        ‖drift j x‖ ≤ (d : ℝ) * Real.sqrt ((d + 4 : ℝ) * gaussianLogScale γ)) ∧
        ∀ x ∈ openCube (0 : Vec d) l, ∀ y ∈ openCube (0 : Vec d) l,
          ‖drift j x - drift j y‖ ≤ (d : ℝ) * Real.sqrt ((d + 4 : ℝ) * gaussianLogScale γ) * ‖x - y‖ := by
  let ℓ := gaussianLogScale γ
  have hℓ : 1 ≤ ℓ := gaussianLogScale_ge_one γ
  let R : ℕ := ⌈3 * ℓ⌉₊
  let T := Real.sqrt ((d + 4 : ℝ) * ℓ)
  have hT : 1 ≤ T := by
    apply Real.le_sqrt_of_sq_le
    have hd := Nat.cast_nonneg (α := ℝ) d
    nlinarith
  let O (a : Grid d R) (j : ShellSequence d) := ShellField.j2Observable d (ShellField.translate (gridCenter a) (j 0))
  have hO (a : Grid d R) : Measurable (O a) := (ShellField.j2Observable_measurable d).comp
    ((ShellField.measurable_translate _).comp (measurable_pi_apply 0))
  have htail (a : Grid d R) : P.toMeasure {j | T < O a j} ≤ ENNReal.ofReal (Real.exp (-(T ^ 2))) := by
    have hτ := Shell.measurePreserving_translate hP (gridCenter a)
    have heq : {j | T < O a j} = ShellField.translateSequence (gridCenter a) ⁻¹'
        {j | T < ShellField.j2Observable d (j 0)} := rfl
    have hm : MeasurableSet {j : ShellSequence d | T < ShellField.j2Observable d (j 0)} :=
      measurableSet_lt measurable_const ((ShellField.j2Observable_measurable d).comp (measurable_pi_apply 0))
    rw [heq, hτ.measure_preimage hm.nullMeasurableSet]
    obtain ⟨_, _, h2, _, _, _⟩ := hP
    exact h2.gaussian_tail T hT
  let E := ⋂ a : Grid d R, {j | O a j ≤ T}
  refine ⟨E, MeasurableSet.iInter fun a => measurableSet_le (hO a) measurable_const, ?_, ?_⟩
  · have heq : Eᶜ = ⋃ a : Grid d R, {j | T < O a j} := by
      ext j
      simp only [E, mem_compl_iff, mem_iInter, not_forall, mem_ofPred_eq, not_le, mem_iUnion]
    rw [heq]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => htail a).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hR : (R : ℝ) ≤ 3 * ℓ + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 3 * ℓ)).le
    have hcard : (Fintype.card (Grid d R) : ℝ) ≤ (17 * ℓ) ^ d := by
      simp only [Grid, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      gcongr
      linarith
    have hT2 : T ^ 2 = (d + 4 : ℝ) * ℓ := Real.sq_sqrt (by positivity)
    have hexp : ℓ ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
    have hgexp : Real.exp (-4 * ℓ) ≤ γ ^ 4 := by
      have hlog := Real.log_neg hg.1 (by linarith [hg.2])
      have h : -4 * ℓ ≤ 4 * Real.log γ := by dsimp [ℓ, gaussianLogScale]; rw [abs_of_neg hlog]; linarith
      calc
        _ ≤ Real.exp (4 * Real.log γ) := Real.exp_le_exp.mpr h
        _ = _ := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hg.1]
    calc
      _ ≤ (17 * ℓ) ^ d * Real.exp (-(T ^ 2)) := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ ≤ (17 * Real.exp ℓ) ^ d * Real.exp (-(T ^ 2)) := by gcongr
      _ = (17 : ℝ) ^ d * Real.exp (-4 * ℓ) := by rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, hT2]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgexp (by positivity)
  · intro j hj
    have hgrid : ∀ a : Grid d R, O a j ≤ T := fun a => mem_iInter.mp hj a
    have hr (x : Vec d) (hx : x ∈ openCube 0 l) : ‖x‖ < (R : ℝ) := by
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall 0 hl, Metric.mem_ball, dist_zero_right] at hx
      exact hx.trans (lt_of_lt_of_le (by linarith) (Nat.le_ceil _))
    have hconv : Convex ℝ (openCube (0 : Vec d) l) := by
      rw [SpontaneousStochasticity.Classical.openCube_eq_supBall 0 hl]
      exact convex_ball _ _
    exact drift_bounds_of_derivatives j hconv
      (fun x hx => (derivative_bounds_on_grid j hgrid (hr x hx)).1)
      (fun x hx => (derivative_bounds_on_grid j hgrid (hr x hx)).2)

end

end SpontaneousStochasticity.Sharp.Elliptic
