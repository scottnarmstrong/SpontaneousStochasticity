module

public import SpontaneousStochasticity.PathResults.LocalizedResponse.Probability
import SpontaneousStochasticity.Sharp.Elliptic.FlipLaw

/-! # One event for the signed Green bounds and both exit estimates -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

open Sharp.Elliptic

variable {γ c B C A : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- An operator satisfying the Green estimate at the terminal scale. -/
@[expose] def Controlled (Q : Set (Vec d)) (ν a r : ℝ) (k : CoeffField d) : Prop :=
  ∃ G, greenDifference Q ν a k G ∧ greenNorm Q G ≤ ENNReal.ofReal r

/-- Exit control for the inner ninth and both signed Green estimates. -/
structure Good (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (ν : Ioi (0 : ℝ))
    (l a : ℝ) (t : ℝ≥0) (D : ℝ) (j : OmegaReg d γ) : Prop where
  exit : ∀ x ∈ openCube 0 (l/9), (livePathLawFor hd hg j ν x).toMeasure
    {w | ContinuousPath.exitTime (openCube 0 (l/3)) w ≤ (t : ℝ≥0∞)} ≤ ENNReal.ofReal (γ^4)
  plus : Controlled (openCube 0 l) ν a (D * noise γ * t) (anchoredStream hg j)
  minus : Controlled (openCube 0 l) ν a (D * noise γ * t) (-anchoredStream hg j)

private theorem signed_control (hg : 0 < γ ∧ γ ≤ 1/32) (hB : 0 < B) (hC : 0 < C)
    (hq : 10 * gaussianLogScale γ ≤ B⁻¹ * γ⁻¹ * |Real.log γ|⁻¹)
    {E : ShellSequence d → ℝ} (hE : amplitude P γ B E)
    {ν : Ioi (0 : ℝ)} {Q : Set (Vec d)} {a : ℝ} {t : ℝ≥0} (neg : Bool)
    (hm : MeasurePreserving (signedShift 0 neg) P.toMeasure P.toMeasure)
    (h : ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
      let k := anchoredStream hg ⟨j,hj⟩
      Controlled Q ν a (C * (E (signedShift 0 neg j) + Real.sqrt γ * gaussianLogScale γ) *
        gaussianLogScale γ * t) (if neg then -k else k)) :
    Likely P (γ^4) (fun j => ∀ hj : j ∈ OmegaReg d γ,
      let k := anchoredStream hg ⟨j,hj⟩
      Controlled Q ν a (C * (ampFactor B + 1) * noise γ * t) (if neg then -k else k)) := by
  apply (((likely_amplitude hg hB hq hE).pull hm).with_ae h).imp
  rintro j ⟨he,hj,G,hG,hg'⟩ _
  refine ⟨G,hG,hg'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hℓ := gaussianLogScale_pos γ
  calc
    _ ≤ C * (ampFactor B * eta γ + eta γ) * gaussianLogScale γ * t := by
      gcongr
      exact sqrt_mul_log_le_eta γ hg.1
    _ = _ := by unfold noise eta; ring

/-- Lemma 9.3 at terminal time, with the same depth in the tail bound
and path estimate. The two samples share a measurable good set. -/
theorem sample_controls (hD : diffusiveCubesStmt) (hd : 2 ≤ d) (hc : 0 < c) :
    ∃ (g : Ioc (0 : ℝ) (1/32)) (A D : ℝ), 1 ≤ A ∧ 0 < D ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ c P →
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      ∀ t : ℝ≥0, 0 < t →
        let R := inviscidSpreadingLength hg hc t
        Interfaces.Gauss.isGaussianTimeScale R 0 →
        let a := R^2 / (t : ℝ)
        ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 → ∀ M : ℤ, diffusiveSide γ A a t M →
          let l := (3 : ℝ)^M
          (∀ σ : ℝ≥0, 0 < σ → (σ : ℝ) ≤ 2*R^2 →
            Spectrum.heatLaw d σ (openCube 0 (l/9))ᶜ ≤ ENNReal.ofReal (γ^4)) ∧
          Likely P (6*γ^4) (fun j => ∀ hj : j ∈ regularPair d γ,
            Good hd hg ν l a t D ⟨j,hj.1⟩ ∧ Good hd hg ν l a t D ⟨flipZero j,hj.2⟩) := by
  obtain ⟨g,p,A,C,b,B,hA,hC,hb,hB,H⟩ := hD d hd c hc
  let u := 48 * p.delta.1 ^ (-2 : ℤ)
  have hu : 0 < u := by have := p.delta.2.1; unfold u; positivity
  obtain ⟨g',hsmall⟩ := small_parameters hB hb hu
  let D := C * (ampFactor B + 1)
  have hD' : 0 < D := mul_pos hC (add_pos (ampFactor_pos hB) one_pos)
  refine ⟨⟨min g.1 g'.1, lt_min g.2.1 g'.2.1, (min_le_left _ _).trans g.2.2⟩,
    A,D,hA,hD',?_⟩
  intro γ hγ P hP hg t ht R hR a ν hν M hM l
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hγ.2
  obtain ⟨hq,he⟩ := hsmall γ hγ.1 h₂
  obtain ⟨_,htail,hcube⟩ := H γ ⟨hγ.1,h₁⟩ P hP
  obtain ⟨E,hE,hG,hT⟩ := hcube ν hν M
  have htr : 0 < (t : ℝ) := ht
  have hlow : γ * (t : ℝ) / 2 ≤ (t : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hg.2 htr.le,htr]
  obtain ⟨_,hx,hs,hg'⟩ := hT t ht hR t hlow le_rfl hM
  have el : (3 : ℝ)^(M-2) = l/9 := by unfold l; rw [zpow_sub₀ (by norm_num)]; norm_num
  have em : (3 : ℝ)^(M-1) = l/3 := by unfold l; rw [zpow_sub₀ (by norm_num)]; norm_num
  rw [el] at hs
  refine ⟨fun σ hσ hσ' => hs σ hσ (hσ'.trans_eq ?_), ?_⟩
  · change 2*R^2 = 2*(R^2/(t : ℝ))*t
    field_simp
  have ht' : Likely P (γ^4) (fun j => threshold hP p ν (M-1) 0 j ≤ ENNReal.ofReal u) := by
    apply likely_of_bad
    simp only [not_le]
    exact (htail ν (M-1) 0 u le_rfl).trans (ENNReal.ofReal_le_ofReal he)
  have sign (neg : Bool) := signed_control hg hB hC hq hE (ν := ν) (Q := openCube 0 l)
    (a := a) (t := t) neg (hG 0 neg).1 (hg' 0 neg)
  have one : Likely P (γ^4 + (γ^4 + γ^4)) (fun j => ∀ hj : j ∈ OmegaReg d γ,
      Good hd hg ν l a t D ⟨j,hj⟩) := by
    apply (ht'.and ((sign false).and (sign true) (by positivity) (by positivity))
      (by positivity) (by positivity)).imp
    rintro j ⟨hthr,hpos,hneg⟩ hj
    refine ⟨?_,hpos hj,hneg hj⟩
    have hex := hx 0 ⟨j,hj⟩ hthr false
    rw [el,em] at hex
    exact hex
  rw [show 6*γ^4 = (γ^4 + (γ^4 + γ^4)) + (γ^4 + (γ^4 + γ^4)) by ring]
  exact (one.and (one.pull (measurePreserving_flipZero hP)) (by positivity) (by positivity)).imp
    fun _ h hj => ⟨h.1 hj.1, h.2 hj.2⟩

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
