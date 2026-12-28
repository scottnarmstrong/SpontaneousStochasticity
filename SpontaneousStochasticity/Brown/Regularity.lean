module

public import SpontaneousStochasticity.Brown.Heat
public import MarkovProcess.Kernel.KolmogorovMoments

/-!
# Kolmogorov regularity of the product heat kernels

The fourth power of the supremum distance is bounded by the sum of the
coordinate fourth powers. The one-dimensional heat moment bound therefore
gives the regularity needed to apply the stopped generator identity.
-/

public section

namespace SpontaneousStochasticity.Brown

open Homogenization MarkovProcess MarkovProcess.SubMarkovKernelSemigroup
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem brownian_pi_edist_rpow_le (x y : Vec d) :
    edist x y ^ (4 : ℝ) ≤ ∑ i : Fin d, edist (x i) (y i) ^ (4 : ℝ) := by
  by_cases hd : d = 0
  · subst d
    simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    obtain ⟨i, hi, he⟩ := (Finset.univ : Finset (Fin d)).exists_mem_eq_sup
      Finset.univ_nonempty (fun i => edist (x i) (y i))
    rw [edist_pi_def, he]
    exact Finset.single_le_sum (f := fun i => edist (x i) (y i) ^ (4 : ℝ)) (fun _ _ => zero_le) hi

/-- The vector heat kernels satisfy the fourth-moment Kolmogorov criterion. -/
theorem brownianHeat_hasKolmogorovMoments (sigma : Set.Ioi (0 : ℝ)) :
    (brownianHeatSemigroup d sigma).HasKolmogorovMoments 4 2
      ((d : NNReal) * gaussianFourthMoment * brownianVarianceRate sigma ^ 2) := by
  refine ⟨by norm_num, by norm_num, fun t x => ?_⟩
  let a := brownianVarianceRate sigma * t
  let mu := Measure.pi (fun i => gaussianReal (x i) a)
  rw [brownianHeatSemigroup_apply]
  change ∫⁻ y, edist y x ^ (4 : ℝ) ∂mu ≤ _
  have hMeas (i : Fin d) : Measurable (fun y : ℝ => edist y (x i) ^ (4 : ℝ)) :=
    (measurable_edist_left (x := x i)).pow_const 4
  have hEval (i : Fin d) : mu.map (Function.eval i) = gaussianReal (x i) a := by
    change (Measure.pi (fun j => gaussianReal (x j) a)).map (Function.eval i) = _
    rw [Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
  have hMom (i : Fin d) :
      (∫⁻ y, edist (y i) (x i) ^ (4 : ℝ) ∂mu) ≤ (gaussianFourthMoment : ℝ≥0∞) * (a : ℝ≥0∞) ^ (2 : ℝ) := by
    change (∫⁻ y, (fun z : ℝ => edist z (x i) ^ (4 : ℝ)) (Function.eval i y) ∂mu) ≤ _
    rw [← lintegral_map (hMeas i) (measurable_pi_apply i), hEval i, ← heatSemigroup_apply]
    exact hasKolmogorovMoments_heatSemigroup.lintegral_edist_le a (x i)
  calc
    _ ≤ ∫⁻ y, ∑ i : Fin d, edist (y i) (x i) ^ (4 : ℝ) ∂mu :=
      lintegral_mono fun y => brownian_pi_edist_rpow_le y x
    _ ≤ ∑ i : Fin d, (gaussianFourthMoment : ℝ≥0∞) * (a : ℝ≥0∞) ^ (2 : ℝ) := by
      have hm (i : Fin d) : Measurable (fun y : Vec d => edist (y i) (x i) ^ (4 : ℝ)) :=
        (hMeas i).comp (measurable_pi_apply i)
      rw [lintegral_finsetSum _ (fun i _ => hm i)]
      exact Finset.sum_le_sum fun i _ => hMom i
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.rpow_ofNat,
        a, mul_pow]
      ac_rfl

theorem brownianHeat_kolmogorovRegular (sigma : Set.Ioi (0 : ℝ)) :
    (brownianHeatSemigroup d sigma).KolmogorovRegular
      (brownianHeatSemigroup_isConservative sigma) :=
  KolmogorovRegular.of_hasKolmogorovMoments _ _ (brownianHeat_hasKolmogorovMoments sigma)

end SpontaneousStochasticity.Brown
