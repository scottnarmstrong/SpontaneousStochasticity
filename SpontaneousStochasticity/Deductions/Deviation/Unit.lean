module

public import SpontaneousStochasticity.Deductions.Deviation.Response
public import SpontaneousStochasticity.Deductions.Deviation.Rates

/-! # The lower bound at positive viscosity -/

public section

namespace SpontaneousStochasticity.Deductions.Deviation

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp Sharp.Flip PathResults
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

variable {d : ℕ} {γ cstar : ℝ}

variable {P : ProbabilityMeasure (ShellSequence d)}

theorem endpoint_zero (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (hc : 0 < cstar)
    (ν : Ioi (0 : ℝ)) (t : ℝ≥0) (ht : 0 < t) (j : OmegaReg d γ) :
    endpoint hd hg ν t (inviscidSpreadingLength hg hc t) j 0 =
      rescaledTimeLaw hg hc t ht (livePathLawFor hd hg j ν 0) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [endpoint, displacementLaw, ProbabilityMeasure.toMeasure_map, sub_zero]
  rfl

/-- Step 4 of Proposition 2.12 at zero shell index. -/
theorem unit_bound (sg : signalStmt) (fr : PathResults.flipResponseStmt)
    (ga : gaussianApproximationStmt) (hd : 2 ≤ d) (hc : 0 < cstar) :
    ∃ (g : Ioc (0 : ℝ) (1/32)) (b : ℝ), 0 < b ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      Translation hd hg →
      ∀ (t : ℝ≥0), 0 < t →
        Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) 0 →
        ∀ ν : Ioi (0 : ℝ), ν.val ≤ 1 → ∀ i : Fin d,
          b * Real.sqrt γ ≤ ∫ j, detector i
            (endpoint hd hg ν t (inviscidSpreadingLength hg hc t) j 0) ∂regLaw γ P := by
  obtain ⟨a,ha,hs⟩ := sg d hd cstar hc
  obtain ⟨g₁,H,_,hf⟩ := fr d hd cstar hc
  obtain ⟨Cd,_,hgau⟩ := ga d hd
  obtain ⟨g₂,C,_,hx⟩ := hgau cstar hc
  have hp : 0 < gain cstar a := by unfold gain; positivity
  obtain ⟨g₃, he⟩ := threshold d C H _ (half_pos hp)
  let g : Ioc (0 : ℝ) (1/32) := ⟨min g₁.val (min g₂.val g₃.val),
    lt_min g₁.2.1 (lt_min g₂.2.1 g₃.2.1), (min_le_left _ _).trans g₁.2.2⟩
  refine ⟨g, gain cstar a / 4, by positivity, ?_⟩
  intro γ hγ P hP hg tr t ht hscale ν hν i
  have hmin : γ ≤ min g₁.val (min g₂.val g₃.val) := hγ.2
  rw [le_min_iff, le_min_iff] at hmin
  obtain ⟨h₁,h₂,h₃⟩ := hmin
  let R := inviscidSpreadingLength hg hc t
  have hr : R ∈ Ico (1 : ℝ) 3 := by
    simpa only [Interfaces.Gauss.isGaussianTimeScale, zero_add, zpow_zero, zpow_one,
      mem_Ico, R] using hscale
  have hrp := zero_lt_one.trans_le hr.1
  obtain ⟨hS,hfull,hresp⟩ := hf γ ⟨hγ.1,h₁⟩ P hP
  obtain ⟨_,_,hi₁,he₁,hm₁⟩ := hresp t ht hscale ν hν i 1 (by simp)
  obtain ⟨_,_,hi₂,he₂,hm₂⟩ := hresp t ht hscale ν hν i 2 (by simp)
  obtain ⟨hint,hsig⟩ := hs γ hg P hP i R t hr ht
  have hb := response_bound hd hg ν t R i tr hP (full_subtype hS hfull)
    hrp hi₁ hi₂ he₁ he₂ hint
  obtain ⟨E,hE,hm,hprob,good⟩ :=
    (hx γ ⟨hγ.1,h₂⟩ P hP t ht 0 hscale (gaussianLogScale γ)
      (gaussianLogScale_ge_one γ)).1 ν (by simpa using hν)
  let : MeasurableSpace (ProbabilityMeasure (Vec d)) := borel _
  let : BorelSpace (ProbabilityMeasure (Vec d)) := ⟨rfl⟩
  let L := fun j => endpoint hd hg ν t R j 0
  have hL : Measurable L := (endpoint_meas hd hg ν t R).comp (measurable_id.prodMk measurable_const)
  have hcst := mean_cost hP i hL (budget C γ) (fun n hn =>
    mean_loss hP hg i hn hL hm hprob (fun j hj => by
      unfold L R
      rw [endpoint_zero hd hg hc ν t ht]
      exact (good j.val hj).1))
  refine absorb hγ.1 hc ha hr (time_lower hg hc t ht hr.1) (he γ hγ.1 h₃)
    ((hsig.trans hb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  apply add_le_add (mul_le_mul_of_nonneg_left hcst (by norm_num))
  change (∫ j, errorAt hd hg ν t R i 2 j ∂pairLaw γ P) +
    2 * (∫ j, errorAt hd hg ν t R i 1 j ∂pairLaw γ P) ≤ _
  have hx' : H * γ * gaussianLogScale γ ^ (9 + (d : ℝ)/2) = H * rate d γ := by
    rw [rate, mul_assoc]
  exact (add_le_add (hm₂.trans_eq hx') (mul_le_mul_of_nonneg_left
    (hm₁.trans_eq hx') (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring)

end
end SpontaneousStochasticity.Deductions.Deviation
