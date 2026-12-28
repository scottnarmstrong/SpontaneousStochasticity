module

public import SpontaneousStochasticity.Statements.Defs.BoundedLipschitzDist
public import SpontaneousStochasticity.Statements.Defs.GaussianLaw
public import SpontaneousStochasticity.Statements.Defs.RescaledDifferenceLaw
public import SpontaneousStochasticity.Statements.Defs.RescaledTimeLaw
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Tactic.Ring

/-! # Independent differences in the bounded-Lipschitz metric -/

public section

namespace SpontaneousStochasticity.SpreadingTheorem

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal

private theorem spreading_test_abs_le {d : ℕ} (mu eta : ProbabilityMeasure (Vec d))
    (g : Vec d →ᵇ ℝ) (K : ℝ) (hK : 0 ≤ K) (hnorm : ‖g‖ + K ≤ 1)
    (hLip : ∀ x y, |g x - g y| ≤ K * euclideanDist x y) :
    |(∫ x, g x ∂mu.toMeasure) - ∫ x, g x ∂eta.toMeasure| ≤ boundedLipschitzDist mu eta := by
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro _ ⟨f, L, hL, hFL, _, rfl⟩
    have hF : ‖f‖ ≤ 1 := (le_add_of_nonneg_right hL).trans hFL
    calc
      _ ≤ |∫ x, f x ∂mu.toMeasure| + |∫ x, f x ∂eta.toMeasure| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
        ((BoundedContinuousFunction.norm_integral_le_norm (μ := mu.toMeasure) f).trans hF)
        ((BoundedContinuousFunction.norm_integral_le_norm (μ := eta.toMeasure) f).trans hF)
      _ = 2 := by norm_num
  · exact ⟨g, K, hK, hnorm, hLip, rfl⟩

private theorem spreading_integral_sub_abs_le {X : Type*} [MeasurableSpace X]
    {mu : Measure X} [IsProbabilityMeasure mu] {f g : X → ℝ} {a : ℝ}
    (hf : Integrable f mu) (hg : Integrable g mu) (h : ∀ x, |f x - g x| ≤ a) :
    |(∫ x, f x ∂mu) - ∫ x, g x ∂mu| ≤ a := by
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ x, |f x - g x| ∂mu := abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, a ∂mu := integral_mono (hf.sub hg).abs (integrable_const a) h
    _ = a := by simp

private theorem spreading_difference_test {d : ℕ} (mu eta : ProbabilityMeasure (Vec d))
    (g : Vec d →ᵇ ℝ) (K : ℝ) (hK : 0 ≤ K) (hnorm : ‖g‖ + K ≤ 1)
    (hLip : ∀ x y, |g x - g y| ≤ K * euclideanDist x y) :
    |(∫ w : Vec d × Vec d, g (w.1 - w.2) ∂(mu.toMeasure.prod mu.toMeasure)) -
      ∫ w : Vec d × Vec d, g (w.1 - w.2) ∂(eta.toMeasure.prod eta.toMeasure)| ≤
        2 * boundedLipschitzDist mu eta := by
  let G := g.compContinuous ⟨fun w : Vec d × Vec d => w.1 - w.2,
    continuous_fst.sub continuous_snd⟩
  let a := boundedLipschitzDist mu eta
  let mixed := ∫ w, G w ∂(eta.toMeasure.prod mu.toMeasure)
  have hleft : |(∫ w, G w ∂(mu.toMeasure.prod mu.toMeasure)) - mixed| ≤ a := by
    dsimp only [mixed]
    rw [integral_prod_symm _ (G.integrable _), integral_prod_symm _ (G.integrable _)]
    apply spreading_integral_sub_abs_le (G.integrable _).integral_prod_right
      (G.integrable _).integral_prod_right
    intro y
    let T : C(Vec d, Vec d) := ⟨fun x => x - y, continuous_id.sub continuous_const⟩
    apply spreading_test_abs_le mu eta (g.compContinuous T) K hK
    · exact (add_le_add_left (g.norm_compContinuous_le T) _).trans hnorm
    · intro u v
      change |g (u - y) - g (v - y)| ≤ K * euclideanDist u v
      simpa only [sub_eq_add_neg, euclideanDist_add_right] using hLip (u - y) (v - y)
  have hright : |mixed - ∫ w, G w ∂(eta.toMeasure.prod eta.toMeasure)| ≤ a := by
    dsimp only [mixed]
    rw [integral_prod _ (G.integrable _), integral_prod _ (G.integrable _)]
    apply spreading_integral_sub_abs_le (G.integrable _).integral_prod_left
      (G.integrable _).integral_prod_left
    intro x
    let T : C(Vec d, Vec d) := ⟨fun y => x - y, continuous_const.sub continuous_id⟩
    apply spreading_test_abs_le mu eta (g.compContinuous T) K hK
    · exact (add_le_add_left (g.norm_compContinuous_le T) _).trans hnorm
    · intro u v
      change |g (x - u) - g (x - v)| ≤ K * euclideanDist u v
      have he : euclideanDist (x - u) (x - v) = euclideanDist u v := by
        change euclideanNorm ((x - u) - (x - v)) = euclideanDist u v
        rw [sub_sub_sub_cancel_left]
        exact euclideanDist_comm v u
      rw [← he]
      exact hLip (x - u) (x - v)
  calc
    _ ≤ _ := abs_sub_le _ mixed _
    _ ≤ a + a := add_le_add hleft hright
    _ = _ := (two_mul a).symm

/-- The normalized path difference is the difference of the two independent normalized marginals. -/
private theorem spreading_rescaledDifferenceLaw_toMeasure {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) (L : PathLaw d) :
    let mu := (rescaledTimeLaw hg hcstar t ht L).toMeasure
    (rescaledDifferenceLaw hg hcstar t ht L).toMeasure =
      (mu.prod mu).map (fun w : Vec d × Vec d => w.1 - w.2) := by
  let R := inviscidSpreadingLength hg hcstar t
  let f (w : ContinuousPath (Vec d)) : Vec d := R⁻¹ • w t
  have hf : Continuous f := (ContinuousPath.continuous_eval t).const_smul R⁻¹
  change _ = ((L.toMeasure.map f).prod (L.toMeasure.map f)).map _
  have hs : Measurable (fun w : Vec d × Vec d => w.1 - w.2) :=
    (continuous_fst.sub continuous_snd).measurable
  rw [Measure.map_prod_map L.toMeasure L.toMeasure hf.measurable hf.measurable,
    Measure.map_map hs
      (hf.measurable.prodMap hf.measurable)]
  change (L.toMeasure.prod L.toMeasure).map
    (fun w : ContinuousPath (Vec d) × ContinuousPath (Vec d) => R⁻¹ • (w.1 t - w.2 t)) = _
  congr 1
  funext w
  exact smul_sub _ _ _

private theorem spreading_charFun_diagonal {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : HilbertVec d) :
    charFun (multivariateGaussian (0 : HilbertVec d) (Matrix.diagonal (fun _ => a))) x =
      Complex.exp (-(a : ℂ) * (∑ i : Fin d, (x i : ℂ) ^ 2) / 2) := by
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.diagonal (fun _ => ha))]
  have hdot : dotProduct x.ofLp ((Matrix.diagonal (fun _ : Fin d => a)).mulVec x.ofLp) =
      a * (∑ i : Fin d, (x i) ^ 2) := by
    rw [Matrix.diagonal_const_mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change x i * (a * x i) = a * x i ^ 2
    ring
  rw [inner_zero_right, hdot]
  congr 1
  push_cast
  ring

private theorem spreading_gaussian_difference {d : ℕ} :
    let G (a : ℝ) (ha : 0 ≤ a) := (gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => a))
      (Matrix.PosSemidef.diagonal (fun _ => ha))).toMeasure
    ((G 2 (by norm_num)).prod (G 2 (by norm_num))).map (fun w : Vec d × Vec d => w.1 - w.2) =
      G 4 (by norm_num) := by
  let E := HilbertVec d
  let H (a : ℝ) : Measure E := multivariateGaussian 0 (Matrix.diagonal (fun _ => a))
  have hforget : Measurable (HilbertVec.toVec : E → Vec d) :=
    (PiLp.continuous_ofLp 2 _).measurable
  have hv : Measurable (fun w : Vec d × Vec d => w.1 - w.2) :=
    (continuous_fst.sub continuous_snd).measurable
  have he : Measurable (fun w : E × E => w.1 - w.2) :=
    (continuous_fst.sub continuous_snd).measurable
  suffices hh : ((H 2).prod (H 2)).map (fun w : E × E => w.1 - w.2) = H 4 by
    change (((H 2).map HilbertVec.toVec).prod ((H 2).map HilbertVec.toVec)).map _ =
      (H 4).map HilbertVec.toVec
    rw [Measure.map_prod_map _ _ hforget hforget,
      Measure.map_map hv (hforget.prodMap hforget),
      ← hh, Measure.map_map hforget he]
    rfl
  have hn : Measurable (fun x : E => (-1 : ℝ) • x) := (continuous_const_smul _).measurable
  have hprod :
      ((H 2).prod (H 2)).map (fun w : E × E => w.1 - w.2) =
      ((H 2).prod ((H 2).map (fun x : E => (-1 : ℝ) • x))).map (fun w : E × E => w.1 + w.2) := by
    have hadd : Measurable (fun w : E × E => w.1 + w.2) :=
      (continuous_fst.add continuous_snd).measurable
    have hm := Measure.map_prod_map (H 2) (H 2) measurable_id hn
    rw [Measure.map_id] at hm
    rw [hm, Measure.map_map hadd (measurable_id.prodMap hn)]
    congr 1
    funext w
    simp [sub_eq_add_neg]
  rw [hprod]
  let : IsProbabilityMeasure (H 2) :=
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (0 : E) _))
  let : IsProbabilityMeasure ((H 2).map (fun x : E => (-1 : ℝ) • x)) :=
    (Measure.isProbabilityMeasure_map_iff hn.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext x
  rw [Pi.mul_apply, charFun_map_smul]
  change charFun (multivariateGaussian 0 _) x * charFun (multivariateGaussian 0 _) ((-1 : ℝ) • x) =
    charFun (multivariateGaussian 0 _) x
  rw [spreading_charFun_diagonal (by norm_num), spreading_charFun_diagonal (by norm_num),
    spreading_charFun_diagonal (by norm_num), ← Complex.exp_add]
  have hneg (i : Fin d) : ((((-1 : ℝ) • x : E) i) : ℂ) ^ 2 = (x i : ℂ) ^ 2 := by
    change ((-1 * x i : ℝ) : ℂ) ^ 2 = _
    push_cast
    ring
  simp only [hneg]
  congr 1
  push_cast
  ring

/-- Replacing the two normalized marginals in succession costs at most twice the one-law error. -/
theorem spreading_difference_bl_le {d : ℕ} {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (t : ℝ≥0) (ht : 0 < t) (L : PathLaw d) :
    let G (a : ℝ) (ha : 0 ≤ a) := gaussianLaw (0 : Vec d) (Matrix.diagonal (fun _ => a))
      (Matrix.PosSemidef.diagonal (fun _ => ha))
    boundedLipschitzDist (rescaledDifferenceLaw hg hcstar t ht L) (G 4 (by norm_num)) ≤
      2 * boundedLipschitzDist (rescaledTimeLaw hg hcstar t ht L) (G 2 (by norm_num)) := by
  intro G
  let mu := rescaledTimeLaw hg hcstar t ht L
  let eta := G 2 (by norm_num)
  apply csSup_le
  · exact ⟨0, 0, 0, le_rfl, by simp, by simp, by simp⟩
  · rintro _ ⟨g, K, hK, hnorm, hLip, rfl⟩
    have hf : Continuous (fun w : Vec d × Vec d => w.1 - w.2) :=
      continuous_fst.sub continuous_snd
    have he : ((eta.toMeasure.prod eta.toMeasure).map (fun w => w.1 - w.2)) =
        (G 4 (by norm_num)).toMeasure := spreading_gaussian_difference
    rw [spreading_rescaledDifferenceLaw_toMeasure hg hcstar t ht L, ← he,
      integral_map hf.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map hf.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    exact spreading_difference_test mu eta g K hK hnorm hLip

end SpontaneousStochasticity.SpreadingTheorem
