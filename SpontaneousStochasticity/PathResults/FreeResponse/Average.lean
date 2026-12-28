module

public import SpontaneousStochasticity.PathResults.FreeResponse.Rates

/-! # Averaging the error and the contribution of exceptional samples -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

variable {A C t n R l : ℝ} {M : ℤ}

@[expose] def goodConst (d : ℕ) (A C : ℝ) := C + spatialConst d A C + 72

@[expose] def meanConst (d : ℕ) (A C : ℝ) :=
  goodConst d A C + 36 * ((d : ℝ)*24)^2 + 38*C

theorem goodConst_pos (d : ℕ) (hA : 1 ≤ A) (hC : 0 < C) : 0 < goodConst d A C := by
  have := spatialConst_pos d hA hC
  unfold goodConst
  positivity

theorem meanConst_pos (d : ℕ) (hA : 1 ≤ A) (hC : 0 < C) : 0 < meanConst d A C := by
  have := goodConst_pos d hA hC
  unfold meanConst
  positivity

/-- On the localization event only a small multiple of the sample's
Gaussian-weighted energy remains in addition to the deterministic error. -/
theorem good_bound (heat : dirichletHeatStmt)
    {χ : Vec d → ℝ} (w : Window d n R l γ C χ) (hA : 1 ≤ A)
    (hl' : l ≤ 81*A * Real.sqrt (gaussianLogScale γ))
    (ht : t ∈ Ioc (0:ℝ) 9) (hg : γ ∈ Ioc (0:ℝ) 1)
    {i : Fin d} {j : ShellSequence d} (hj : Integrable (energy i R t j) (cyl d t))
    (hvel : ∀ x ∈ openCube 0 l, euclideanNorm (drift j x) ≤ C * Real.sqrt (gaussianLogScale γ))
    (hb : ∀ s ∈ Icc 0 t, IntegrableOn (term j i n R l t χ s) (openCube 0 l))
    (hi : IntegrableOn (fun s => ∫ x in openCube 0 l, term j i n R l t χ s x) (Ioc 0 t))
    {Z : ℂ} (hz : ‖Z - 2 * (∫ s in Ioc 0 t, ∫ x in openCube 0 l, term j i n R l t χ s x)‖ ≤
      C * γ * gaussianLogScale γ ^ (9 + (d : ℝ)/2)) :
    ‖Z - firstVariation i n R t j‖ ≤
      goodConst d A C * rate d γ + (4*γ) * cost i R t j := by
  have he := remove_boundary heat w ht.1 hg.1 hj hvel hb hi
  apply (norm_sub_le_norm_sub_add_norm_sub Z _ _).trans ((add_le_add hz he).trans _)
  rw [mul_assoc C, goodConst]
  change C * rate d γ + _ ≤ _
  linarith only [local_rate d hA w.pos hg ht w.side hl', tail_rate d hg ht]

/-- Integrate a common bound for good and exceptional samples. The latter
incur a penalty proportional to the reciprocal of the disorder parameter. -/
theorem average_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (d : ℕ) (hA : 1 ≤ A) (hC : 0 < C)
    (hg : γ ∈ Ioc (0:ℝ) 1) {E : Set X} (hm : MeasurableSet E)
    (hp : μ Eᶜ ≤ ENNReal.ofReal (C * γ^4))
    {J : X → ℝ} (hi : Integrable J μ) (hj : (∫ x, J x ∂μ) ≤ 9 * ((d : ℝ)*24)^2)
    {err : X → ℝ} (he : Measurable err) (hn : ∀ x, 0 ≤ err x)
    (hb : ∀ᵐ x ∂μ, (x ∈ E → err x ≤ goodConst d A C * rate d γ + (4*γ) * J x) ∧
      err x ≤ 2 + 4*(γ * J x + γ⁻¹*9)) :
    Integrable err μ ∧ (∫ x, err x ∂μ) ≤ meanConst d A C * rate d γ := by
  let K := goodConst d A C * rate d γ
  let B := 2 + 4*(γ⁻¹*9)
  have hg0 := hg.1
  have hK : 0 ≤ K := mul_nonneg (goodConst_pos d hA hC).le
    (hg0.le.trans (gamma_rate d hg0))
  have hB : 0 ≤ B := by unfold B; positivity
  have h1 : Integrable (fun x => K + (4*γ) * J x) μ := (integrable_const (μ := μ) K).add (hi.const_mul (4*γ))
  have h2 := (integrable_const (μ := μ) B).indicator hm.compl
  have hub : ∀ᵐ x ∂μ, ‖err x‖ ≤ (K + (4*γ) * J x) + Eᶜ.indicator (fun _ => B) x := by
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    by_cases h : x ∈ E
    · rw [indicator_of_notMem (notMem_compl_iff.mpr h), add_zero]
      exact hx.1 h
    · rw [indicator_of_mem (mem_compl h)]
      dsimp [B]
      linarith only [hK, hx.2]
  have hie := (h1.add h2).mono' he.aestronglyMeasurable hub
  refine ⟨hie, (integral_mono_ae hie (h1.add h2) ?_).trans ?_⟩
  · exact hub.mono fun x hx => (le_abs_self _).trans hx
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_add (integrable_const K) (hi.const_mul (4*γ)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator hm.compl,
    setIntegral_const, smul_eq_mul]
  have hex : μ.real Eᶜ * B ≤ 38*C * rate d γ := (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hp) hB).trans (exceptional_rate d hC hg)
  have hcost : 4*γ * (∫ x, J x ∂μ) ≤ 36*((d : ℝ)*24)^2 * rate d γ := by
    apply (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 4*γ)).trans
    rw [show 4*γ * (9*((d : ℝ)*24)^2) = 36*((d : ℝ)*24)^2 * γ by ring]
    exact mul_le_mul_of_nonneg_left (gamma_rate d hg0) (by positivity)
  unfold meanConst
  rw [add_mul, add_mul (goodConst ..)]
  exact add_le_add (add_le_add le_rfl hcost) hex

end

end SpontaneousStochasticity.PathResults.FreeResponse
