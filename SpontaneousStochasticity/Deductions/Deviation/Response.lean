module

public import SpontaneousStochasticity.Deductions.Deviation.Average
import SpontaneousStochasticity.Sharp.Flip.HeatEnvelope
import SpontaneousStochasticity.Model.OmegaReg.Measurable
import SpontaneousStochasticity.Sharp.Elliptic.FlipLaw

/-! # The two signed imaginary responses -/

public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

variable (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (ν : Ioi (0 : ℝ))
  (t : ℝ≥0) (R : ℝ) (i : Fin d)

theorem weight_cost (j : OmegaReg d γ) :
    Integrable (fun x => density (R^2) x * cost i (endpoint hd hg ν t R j x)) := by
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  have hm := (cost_cont i).measurable.comp ((endpoint_meas hd hg ν t R).comp
    ((measurable_const (a := j)).prodMk measurable_id))
  apply ((density_integrable (d := d) (R^2)).mul_const 25).mono'
    ((density_measurable _).mul hm).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖density (R^2) x * cost i (endpoint hd hg ν t R j x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_nonneg _ _),
    abs_of_nonneg (cost_mem i _).1]
  exact mul_le_mul_of_nonneg_left (cost_mem i _).2 (density_nonneg _ _)

private theorem linear_diff (a b c e : ℂ) (s : ℝ) (hs : 0 ≤ s)
    (u v : ℝ) (h : |linear a b| ≤ u) (k : |linear c e| ≤ v) :
    |linear (s * (a-c)) (s * (b-e))| ≤ s*u + s*v := by
  rw [show linear (s * (a-c)) (s * (b-e)) = s * (linear a b - linear c e) by
        simp [linear]; ring, abs_mul, abs_of_nonneg hs, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h k)) hs

/-- Step 1 and the integrated linearization in Step 2 of Proposition 2.12. -/
theorem signed_average (j : regularPair d γ)
    (h₁ : Integrable (responseData hd hg i 1 R t ν j))
    (h₂ : Integrable (responseData hd hg i 2 R t ν j)) :
    |linear (∫ x, responseData hd hg i 1 R t ν j x)
      (∫ x, responseData hd hg i 2 R t ν j x)| ≤
      avgCost hd hg ν t R i false j + avgCost hd hg ν t R i true j := by
  have he {f : Vec d → ℂ} (h : Integrable f) : (∫ x, f x).im = ∫ x, (f x).im :=
    (integral_im h).symm
  have hi {f : Vec d → ℂ} (h : Integrable f) :
      Integrable (fun x => (f x).im) := by
    exact h.im
  rw [linear, he h₁, he h₂, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hi h₂).const_mul _) ((hi h₁).const_mul _), avgCost, avgCost,
    ← integral_add (weight_cost hd hg ν t R i (side false j))
      (weight_cost hd hg ν t R i (side true j))]
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono (((hi h₂).const_mul _).sub ((hi h₁).const_mul _)).abs
    ((weight_cost hd hg ν t R i (side false j)).add (weight_cost hd hg ν t R i (side true j)))
  intro x
  have h := linear_diff _ _ _ _ _ (density_nonneg (R^2) x)
    _ _ (linear_le_cost i (endpoint hd hg ν t R (side false j) x))
      (linear_le_cost i (endpoint hd hg ν t R (side true j) x))
  simp only [endpoint_wave, side, Bool.false_eq_true, ite_false, ite_true] at h
  exact h

theorem linear_error (a b c e : ℂ) :
    |linear c e| ≤ |linear a b| + (‖b-e‖ + 2 * ‖a-c‖) := by
  have h (z : ℂ) (r : ℝ) (hr : r ≤ 0) :
      |Real.exp r * z.im| ≤ ‖z‖ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr hr)).trans
      (Complex.abs_im_le_norm _)
  have he : linear a b - linear c e =
      Real.exp (-2) * (b-e).im - 2 * (Real.exp (-5) * (a-c).im) := by
    simp only [linear, Complex.sub_im]
    ring
  have hh := abs_sub_abs_le_abs_sub (linear c e) (linear a b)
  rw [abs_sub_comm, he] at hh
  have hx := abs_sub (Real.exp (-2) * (b-e).im) (2 * (Real.exp (-5) * (a-c).im))
  rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hx
  linarith [h (b-e) (-2) (by norm_num), h (a-c) (-5) (by norm_num)]

variable {P : ProbabilityMeasure (ShellSequence d)}

@[expose] def errorAt (n : ℝ) (j : regularPair d γ) :=
  ‖(∫ x, responseData hd hg i n R t ν j x) - firstVariation i n R t j.val‖

/-- After averaging, the two complex errors enter with bounded coefficients. -/
theorem response_bound (tr : Translation hd hg) (hP : ShellLaw d γ cstar P)
    (hp : MeasurePreserving ((↑) : regularPair d γ → ShellSequence d)
      (pairLaw γ P) P.toMeasure) (hR : 0 < R)
    (h₁ : ∀ j, Integrable (responseData hd hg i 1 R t ν j))
    (h₂ : ∀ j, Integrable (responseData hd hg i 2 R t ν j))
    (e₁ : Integrable (errorAt hd hg ν t R i 1) (pairLaw γ P))
    (e₂ : Integrable (errorAt hd hg ν t R i 2) (pairLaw γ P))
    (hs : Integrable (signal i R t) P.toMeasure) :
    (∫ j, |signal i R t j| ∂P.toMeasure) ≤ Real.exp 6 * R / 4 *
      (2 * (∫ j, cost i (endpoint hd hg ν t R j 0) ∂regLaw γ P) +
        ((∫ j, errorAt hd hg ν t R i 2 j ∂pairLaw γ P) +
          2 * ∫ j, errorAt hd hg ν t R i 1 j ∂pairLaw γ P)) := by
  obtain ⟨ha, ha'⟩ := average_cost hd hg ν t R i tr hP hp hR false
  obtain ⟨hb, hb'⟩ := average_cost hd hg ν t R i tr hP hp hR true
  rw [← hp.integral_comp (MeasurableEmbedding.subtype_coe
    (show MeasurableSet (regularPair d γ) from by
      exact (Model.omegaReg_measurableSet γ).inter
        ((Model.omegaReg_measurableSet γ).preimage (Elliptic.measurePreserving_flipZero hP).measurable)))
    (fun j => |signal i R t j|)]
  rw [two_mul (∫ j, cost i _ ∂regLaw γ P), ← ha', ← show (∫ j, avgCost hd hg ν t R i false j ∂pairLaw γ P) +
      (∫ j, avgCost hd hg ν t R i true j ∂pairLaw γ P) =
      (∫ j, avgCost hd hg ν t R i false j ∂pairLaw γ P) +
      (∫ j, avgCost hd hg ν t R i false j ∂pairLaw γ P) by rw [ha', hb'], ← integral_const_mul,
    ← integral_add ha hb, ← integral_add e₂ (e₁.const_mul 2)]
  have he := integral_add (ha.add hb) (e₂.add (e₁.const_mul 2))
  simp only [Pi.add_apply] at he
  rw [← he, ← integral_const_mul]
  apply integral_mono (hp.integrable_comp_of_integrable hs.abs)
    (((ha.add hb).add (e₂.add (e₁.const_mul 2))).const_mul _)
  intro j
  simp only [Pi.add_apply, signal, abs_mul, abs_of_pos (by positivity : 0 < Real.exp 6 * R / 4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (linear_error _ _ _ _).trans (add_le_add
    (signed_average hd hg ν t R i j (h₁ j) (h₂ j)) le_rfl)

end
end SpontaneousStochasticity.Deductions.Deviation
