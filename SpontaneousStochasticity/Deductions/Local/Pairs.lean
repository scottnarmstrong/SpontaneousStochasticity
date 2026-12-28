module

public import SpontaneousStochasticity.UniformRates.Interfaces.Rates
public import SpontaneousStochasticity.Pairing.Basic
public import SpontaneousStochasticity.Deductions.Local.Iteration
public import SpontaneousStochasticity.Deductions.Local.Loads
public import SpontaneousStochasticity.UniformRates.Cell.Center
import SpontaneousStochasticity.Bilinear.CutoffDatum
import SpontaneousStochasticity.Bilinear.InteriorScales
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PenalizedBoundaryComparison
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import SpontaneousStochasticity.Perturb.HolderCalculus

/-! # The common regularity event on the closed parent cube -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open UniformRates UniformRates.Cell
open Algsuperdiff.Section4.Support Homogenization MeasureTheory Pairing Set
open CutoffRegularity Holdercut Perturb
open scoped ENNReal

/-- The regularity assertion of Proposition 2.2 at the chosen constant. -/
@[expose] def Regularity : Prop :=
  ∀ (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar),
    Interfaces.Common.isCutoffPairingRegularityConstant d cstar (regularityConstant d cstar hc)

/-- Proposition 2.5 uses the zero-trace alternative of Proposition 2.2.
One depth controls both signs on the entire parent cube. -/
private theorem parent_regularity (reg : Regularity) (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    let Creg := regularityConstant d cstar hc
    1 ≤ Creg ∧
    ∃ (kC : ℕ) (C1 gamma0 : ℝ), 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (hγ : 0 < γ) (hsmall : γ ≤ gamma0) (M : ℕ) (ν : Ioi (0 : ℝ)),
        let β := Creg * Real.sqrt γ
        let hg := And.intro hγ (hsmall.trans hcap)
        let X := literalCutoffDepth hP ν C1 (1 - β) kC M 0
        let Q := openCube (0 : Vec d) ((3 : ℝ) ^ M)
        let σ := (effectiveDiffusivity P hP M ν : ℝ)
        Measurable X ∧
        (∀ l : ℕ, P.toMeasure {j | l ≤ X j} ≤
          ENNReal.ofReal (Creg * Real.exp (-Creg * ((l : ℝ) - Creg)))) ∧
        ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
          ∀ (adjoint : Bool) (g : Vec d → Vec d) (u : H10Function Q),
            holdercutDataSeminorm Q g < ∞ →
            IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) +
              (if adjoint then (-1 : ℝ) else 1) • anchoredStream hg ⟨j, hj⟩ x) Q u.toH1Function g →
            ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict Q] u.toH1Function.toFun ∧
              ContinuousOn v (closure Q) ∧
              pairingHolderSeminormOn (closure Q) (1 - β) v ≤ ENNReal.ofReal
                (Creg * (3 : ℝ) ^ (β * (X j : ℝ) / 2) *
                  holdercutEstimateDatum M 0 σ u.toH1Function.toFun g) := by
  intro Creg
  obtain ⟨k, C, gamma0, _, _, hCreg, hg0, hcap, hβcap, htests⟩ :=
    reg d cstar hc
  refine ⟨hCreg, k, C, gamma0, hg0, hcap, hβcap, ?_⟩
  intro γ P hP hγ hsmall M ν β hg X Q σ
  have hC : 0 < Creg := zero_lt_one.trans_le hCreg
  have hβ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall) hC.le).trans hβcap
  have hα : 0 < 1 - β := by linarith only [hβ]
  obtain ⟨_, _, hXm, _, htail, hae⟩ := htests hP hsmall M 0 ν (1 - β) hα le_rfl
  refine ⟨hXm, fun l => ?_, ?_⟩
  · have he : -((1 - (1 - β)) ^ 2 * ((l : ℝ) - Creg)) / (Creg * γ) =
        -Creg * ((l : ℝ) - Creg) := by
      rw [sub_sub_cancel]
      dsimp only [β]
      rw [mul_pow, Real.sq_sqrt hγ.le]
      field_simp [hγ.ne']
    rw [← he]
    exact htail l
  filter_upwards [hae] with j hj
  obtain ⟨_, hjreg, htest⟩ := hj
  refine ⟨hjreg, ?_⟩
  intro adjoint g u hfin hu
  have hw : IsDivFormWeakSolutionOn
      (fun x => (ν : ℝ) • (1 : Mat d) +
        (if !adjoint then (1 : ℝ) else -1) • anchoredStream hg ⟨j, hjreg⟩ x) Q u.toH1Function g := by
    cases adjoint <;> exact hu
  have hR := htest (!adjoint) none (by simp)
  dsimp only [Option.elim] at hR
  rw [zpow_natCast] at hR
  obtain ⟨v, hva, hvc, _, hv⟩ :=
    (hR g hfin u.toH1Function hw (closure Q) (Or.inr ⟨rfl, u, rfl⟩)).1
  rw [inter_eq_right.mpr subset_closure] at hva
  refine ⟨v, hva, hvc, perturb_holder_le_of_pairs ?_⟩
  intro x hx y hy
  rw [Real.norm_eq_abs]
  have hxy := hv x hx y hy
  rw [sub_sub_cancel] at hxy
  exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (by norm_num)
    (mul_nonneg hα.le (show (0 : ℝ) ≤ ((M : ℤ) : ℝ) by positivity)))).trans hxy

open ABKHomogenization Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support DivergenceFormProcess.Form
open Bilinear CutoffRegularity Homogenization Holdercut MeasureTheory Pairing Perturb Resolvent Set
open scoped ENNReal Matrix.Norms.Elementwise

-- Factor out the same spatial power from the potential and the Newton load.
-- The latter then needs only a bound on the cell side divided by σ.
private theorem pair_bound {β σ H P G K A B T L : ℝ} (n : ℤ)
    (hσ : 0 < σ) (hH : 0 ≤ H) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : 1 ≤ T) (hP : P ≤ A * T) (hGL : G ≤ L)
    (hw : σ⁻¹ * (3 : ℝ) ^ (1 * (n : ℝ)) * L ≤ B) :
    (3 : ℝ) ^ (-β * (n : ℝ)) * P * (1 + K * H / σ) +
      σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * G ≤
    (A * (1 + K) + B) * (1 + H / σ) * T * (3 : ℝ) ^ (-β * (n : ℝ)) := by
  let w := (3 : ℝ) ^ (-β * (n : ℝ))
  have hw₀ : 0 ≤ w := by dsimp only [w]; positivity
  have ht := zero_le_one.trans hT
  have hh : 0 ≤ H / σ := by positivity
  have hK' : 1 + K * H / σ ≤ (1 + K) * (1 + H / σ) := by
    rw [mul_div_assoc]
    nlinarith only [hh, hK]
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hP hw₀) hK' (by positivity) (by positivity)
  have he : (3 : ℝ) ^ ((1 - β) * (n : ℝ)) = (3 : ℝ) ^ (1 * (n : ℝ)) * w := by
    dsimp only [w]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  have hg : σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * G ≤ B * (1 + H / σ) * T * w := by
    rw [he, ← mul_assoc, mul_right_comm _ w]
    apply mul_le_mul_of_nonneg_right _ hw₀
    exact (mul_le_mul_of_nonneg_left hGL (by positivity)).trans (hw.trans
      ((le_mul_of_one_le_right hB (le_add_of_nonneg_right hh)).trans
        (le_mul_of_one_le_right (by positivity) hT)))
  refine (add_le_add hp hg).trans_eq ?_
  dsimp only [w]
  ring

/-- On one event all unit data give a signed cell pair. Each pair costs
one factor of the cell side to the power −β and the same parent depth. -/
theorem signed_pairs (reg : Regularity) (size : Scaling)
    (hl : killedSkewResolventL2_linfStmt) (he : killedSkewResolventL2_energyStmt)
    (hn : newtonian_fieldStmt) (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcs : 0 < cstar) :
    let Creg := regularityConstant d cstar hcs
    1 ≤ Creg ∧
    ∃ (kC : ℕ) (C1 gamma0 : ℝ), 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ gamma0),
        Creg * Real.sqrt γ ≤ 1 / 4 ∧
        ∀ (M : ℕ) (l : Ioi (0 : ℝ)), ∃ C : ℝ, 0 < C ∧
          ∀ (lam : Ioi (0 : ℝ)), l ≤ lam →
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
            (ν : Ioi (0 : ℝ)) (n : ℤ) (z : Vec d),
            let β := Creg * Real.sqrt γ
            let R := (3 : ℝ) ^ M
            let Q := openCube (0 : Vec d) R
            let U := openCube z ((3 : ℝ) ^ (n + 1))
            let σ := (effectiveDiffusivity P hP n ν : ℝ)
            let X := literalCutoffDepth hP ν C1 (1 - β) kC M 0
            let hg := And.intro hγ (hsmall.trans hcap)
            n + 2 ≤ (M : ℤ) → U ⊆ Q →
            Measurable X ∧
            (∀ l : ℕ, P.toMeasure {j | l ≤ X j} ≤
              ENNReal.ofReal (Creg * Real.exp (-Creg * ((l : ℝ) - Creg)))) ∧
            ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
              let κ := Cutoff.cutoff n (Gauge.cutoffSampleOfOmegaReg hγ ⟨j, hj⟩)
              let H := (upperShellSize ⟨j, hj⟩ n z).toReal
              ∀ (adjoint : Bool) (f : UnitLoad Q),
                let j' := if adjoint then ShellField.negateSequence j else j
                let u := killedResolventOnSamples hg j' 0 R ν.property lam.property.le f.1.1
                ∃ (v : H1Function U) (F : Vec d → Vec d),
                  (ZeroTraceSobolev.gradient u : Vec d → HilbertVec d) =ᵐ[volume.restrict U]
                    HilbertVec.ofVec ∘ v.grad ∧
                  ContinuousOn v.toFun (closure U) ∧ ContinuousOn F (closure U) ∧
                  IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) +
                    (if adjoint then (-1 : ℝ) else 1) • κ x) U v F ∧
                  holderPairNorm n β σ U v.toFun F ≤ ENNReal.ofReal
                    (C * (1 + H / σ) * (3 : ℝ) ^ (β * (X j : ℝ) / 2) * (3 : ℝ) ^ (-β * (n : ℝ))) := by
  intro Creg
  obtain ⟨hCreg, kC, C1, gR, hgR, gRcap, hβcap, htests⟩ := parent_regularity reg d cstar hcs
  have hCreg' : 0 < Creg := zero_lt_one.trans_le hCreg
  obtain ⟨gD, hgD, _, hD⟩ := size d cstar hcs
  obtain ⟨C₀, hC₀, hload⟩ := scaled_load hl he hn d hd
  let g0 := min gR gD
  refine ⟨hCreg, kC, C1, g0, lt_min hgR hgD, (min_le_left _ _).trans gRcap, ?_⟩
  intro γ hγ hsmall
  have hsmallR := hsmall.trans (min_le_left gR gD)
  have hsmallD := hsmall.trans (min_le_right gR gD)
  have hγcap : γ ≤ 1 / 32 := hsmallR.trans gRcap
  have hγlt : γ < 1 := hγcap.trans_lt (by norm_num)
  let β := Creg * Real.sqrt γ
  let α := 1 - β
  have hβ : 0 < β := mul_pos hCreg' (Real.sqrt_pos.2 hγ)
  have hβ₁ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmallR) hCreg'.le).trans hβcap
  refine ⟨hβ₁, ?_⟩
  intro M l
  let R := (3 : ℝ) ^ M
  let A := 1 / 2 * Real.sqrt (cstar / γ)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hR : 0 < R := pow_pos (by norm_num) _
  -- B₁ bounds the regularity datum on the parent. B₂ controls the
  -- Newton load after restriction and diffusivity normalization.
  let G₁ := C₀ * (3 : ℝ) ^ ((M : ℝ) / 2)
  let G₂ := C₀ * R / (β * (3 : ℝ) ^ (α * (M : ℝ)))
  let B₁ := (l : ℝ)⁻¹ + A⁻¹ * (3 : ℝ) ^ ((3 / 2 - γ) * (M : ℝ)) * G₁
  let B₂ := A⁻¹ * (3 : ℝ) ^ ((1 - γ) * (M : ℝ)) * G₂
  let K := (d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 6
  let C := Creg * B₁ * (1 + K) + B₂
  have hl : 0 < (l : ℝ) := l.property
  have hG₁ : 0 ≤ G₁ := by dsimp only [G₁]; positivity
  have hG₂ : 0 ≤ G₂ := by dsimp only [G₂]; positivity
  have hB₁ : 0 < B₁ := by dsimp only [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity) hB₂
  refine ⟨C, hC, ?_⟩
  intro lam hlam P hP ν n z β' R' Q U σ X hg hn hUsub
  obtain ⟨hXm, hXt, hae⟩ := htests hP hγ hsmallR M ν
  refine ⟨hXm, hXt, ?_⟩
  filter_upwards [hae] with j hj
  obtain ⟨hj, hparent⟩ := hj
  refine ⟨hj, ?_⟩
  intro κ H adjoint f j' u
  let jreg : OmegaReg d γ := ⟨j, hj⟩
  let b := if adjoint then killedNegateSample jreg else jreg
  obtain ⟨u₀, g, hu₀, hum, hsup, _, hweak, hgc, hGhalf, hGalpha, hhalf, halpha⟩ :=
    hload hg b M ν lam β hβ (hβ₁.trans_lt (by norm_num)) f.1.1 f.1.2
  have hF : lpNorm f.1.1 ∞ (volume.restrict Q) ≤ 1 := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top f.2).trans_eq ENNReal.toReal_one
  have hsup' := hsup.trans ((mul_le_of_le_one_right (inv_nonneg.mpr lam.property.le) hF).trans
    (inv_anti₀ hl (show l.1 ≤ lam.1 from hlam)))
  have hhalf' := hhalf.trans (mul_le_of_le_one_right hG₁ hF)
  have halpha' := halpha.trans (mul_le_of_le_one_right hG₂ hF)
  have hUdom := killed_openCube_domain z ((3 : ℝ) ^ (n + 1))
  have hU : IsOpen U := hUdom.isOpen
  let t : ℝ := if adjoint then -1 else 1
  let h : CoeffField d := fun x => t • upperShellField jreg n z x
  have hfull : IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) +
      t • anchoredStream hg jreg x) Q u₀.toH1Function g := by
    cases adjoint
    · simpa only [b, t, Bool.false_eq_true, ite_false, one_smul] using hweak
    · simpa only [b, t, ite_true, neg_one_smul, killed_anchoredStream_negate] using hweak
  let σQ := (effectiveDiffusivity P hP M ν : ℝ)
  have hQQ : openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℤ)) ⊆ Q := by
    rw [zpow_natCast]
  obtain ⟨hgQ, hdatum⟩ := bilinear_restricted_holder_datum M 0
    (effectiveDiffusivity P hP M ν).property (inv_nonneg.mpr hl.le)
    hum hsup' hGhalf hhalf' hQQ
  rw [zpow_natCast] at hgQ
  obtain ⟨w, hwa, hwc, hPnorm⟩ := hparent adjoint g u₀ hgQ hfull
  -- Restrict the continuous version while retaining the original gradient.
  have hva : w =ᵐ[volume.restrict U] u₀.toH1Function.toFun :=
    hwa.filter_mono (ae_mono (Measure.restrict_mono hUsub le_rfl))
  let v := h1FunctionWithAeRepresentative (u₀.toH1Function.restrict hU hUsub) w hva
  have hvc : ContinuousOn v.toFun (closure U) := hwc.mono (closure_mono hUsub)
  let P₀ := pairingHolderSeminormOn U α v.toFun
  let G₀ := pairingHolderSeminormOn U α (HilbertVec.ofVec ∘ g)
  let T := (3 : ℝ) ^ (β * (X j : ℝ) / 2)
  have hT : 1 ≤ T := Real.one_le_rpow (by norm_num) (by positivity)
  have hPle : P₀ ≤ pairingHolderSeminormOn (closure Q) α w :=
    perturb_holder_mono (hUsub.trans subset_closure)
  have hP₀ := (hPle.trans hPnorm).trans_lt ENNReal.ofReal_lt_top
  have hGle : G₀ ≤ pairingHolderSeminormOn (closure Q) α (HilbertVec.ofVec ∘ g) :=
    perturb_holder_mono (hUsub.trans subset_closure)
  have hG₀ := hGle.trans_lt hGalpha
  have hGa : G₀.toReal ≤ G₂ := (ENNReal.toReal_mono hGalpha.ne hGle).trans halpha'
  have hlo (m : ℤ) := (hD γ hγ hsmallD P hP m ν).2.2.2.1
  have hdatum' : holdercutEstimateDatum M 0 σQ u₀.toH1Function.toFun g ≤ B₁ := by
    have hh := bilinear_diffusivity_weight_le hA le_rfl (show γ ≤ (3 / 2 : ℝ) by linarith only [hγcap])
      (hlo M)
    rw [Int.cast_natCast] at hdatum hh
    rw [show (3 : ℝ) * (M : ℝ) / 2 = 3 / 2 * (M : ℝ) by ring] at hdatum
    exact hdatum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hG₁))
  have hPr : P₀.toReal ≤ Creg * B₁ * T := by
    have hPw : P₀ ≤ ENNReal.ofReal (Creg * T * B₁) := (hPle.trans hPnorm).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdatum' (by positivity)))
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPw
    rwa [ENNReal.toReal_ofReal (by positivity), mul_right_comm] at hr
  -- The sign of the transferred load is carried by the matrix field h.
  let ℓ (x : Vec d) := g x + (v.toFun x - v.toFun z) • matFieldDiv h x
  have hcg : ContinuousOn g (closure U) := hgc.mono (closure_mono hUsub)
  have hℓ : ContinuousOn ℓ (closure U) := by
    have hh : ContDiff ℝ 1 h := ((upperShellField_contDiff hγlt jreg n z).of_le (by norm_num)).const_smul t
    have hc : Continuous (matFieldDiv h) :=
      continuous_pi fun i => continuous_matFieldDiv_apply (fun p q => contDiff_pi.mp (contDiff_pi.mp hh p) q) i
    exact hcg.add ((hvc.sub continuousOn_const).smul hc.continuousOn)
  let : IsFiniteMeasure (volume.restrict U) := hUdom.isFiniteMeasure_restrict_volume
  have hmem : MemVectorL2 U g := by
    exact (perturb_memLp_top_of_continuousOn_closure hU.measurableSet
      hUdom.isBoundedDomain.isBounded.isCompact_closure hcg).mono_exponent le_top
  have hloc := center_load hg jreg n z ν adjoint u₀.toH1Function g hUsub
    v.toFun hva hmem hfull
  have hcut : IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) + t • κ x) U v ℓ := by
    intro φ
    exact hloc φ
  have hclass : u = ZeroTraceSobolev.ofH10Function u₀ := by
    have hneg : ShellField.negateSequence j ∈ OmegaReg d γ := (killedNegateSample jreg).property
    rw [hu₀]
    cases adjoint <;>
      simp [u, j', b, killedResolventOnSamples, hj, hneg, killedNegateSample, jreg, R']
  refine ⟨v, ℓ, ?_, hvc, hℓ, hcut, ?_⟩
  · rw [hclass, ZeroTraceSobolev.gradient_ofH10Function]
    exact u₀.toH1Function.coeFn_gradToHilbertVectorL2.filter_mono
      (ae_mono (Measure.restrict_mono hUsub le_rfl))
  · refine (center_pair_norm hγlt jreg n z hβ.le (hβ₁.trans_lt (by norm_num))
      (effectiveDiffusivity P hP n ν).property adjoint v.toFun g
      hP₀ hG₀).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hs := bilinear_diffusivity_weight_le hA (show n ≤ (M : ℤ) by omega) hγlt.le (hlo n)
    rw [Int.cast_natCast] at hs
    exact pair_bound n (effectiveDiffusivity P hP n ν).property ENNReal.toReal_nonneg
      hK (mul_nonneg hCreg'.le hB₁.le) hB₂ hT hPr hGa
      (mul_le_mul_of_nonneg_right hs hG₂)

end SpontaneousStochasticity.Deductions.Local
