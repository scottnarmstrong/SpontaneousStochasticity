module

public import SpontaneousStochasticity.Deductions.Balance.Limits
public import SpontaneousStochasticity.Interfaces.Coverage.Stationary
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OccupationVariance
import SpontaneousStochasticity.Yaglom.SmoothScalar.Variational
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsSmoothResolvent
import SpontaneousStochasticity.Statements.Defs.Yaglom.StreamVelocity
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import Homogenization.CoarseGraining.ThetaEllipticity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import SpontaneousStochasticity.Energyform.WeakOperators
import Homogenization.Sobolev.H1.BasicLemmas
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.Shell.Actions

/-! # The common two-point flux and the stationary Yaglom limits -/

public section

namespace SpontaneousStochasticity.Deductions.Balance

open Yaglom CurrentResults
open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory
  TopologicalSpace TemperedDistribution
open scoped Distributions ENNReal NNReal Topology Matrix.Norms.Elementwise

/-- Lemma 12.1 for the smooth scalar and for every regular sample. -/
theorem twoPointBalance (smooth : smoothBalanceStmt) (res : Interfaces.Energyform.dissResolventStmt)
    (d : ℕ) (_hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (lam nu : PosReal) (f : WholeL2 d) :
    (∀ h : SmoothStream d, ∃! w : H1Pair d, IsSmoothResolvent h nu lam f w) ∧
    (∀ h w, IsSmoothResolvent h nu lam f w → ∀ r : PosReal,
      (∀ e : UnitSphere d, Integrable (smoothFluxDensity h w.1 r e)) ∧
      Integrable (fun e : UnitSphere d => ∫ x, smoothFluxDensity h w.1 r e x) (directionMeasure d) ∧
      IsBalance nu lam f w r (smoothFlux h w.1 r)) ∧
    ∃ Y : OmegaReg d gamma → PosReal → ℝ,
      (∀ r, Measurable (fun j => Y j r)) ∧
      ∀ j : OmegaReg d gamma, ∃! w : H1Pair d,
        IsWholeSpaceWeakResolvent hg j nu lam.1 f w ∧
        let k := fun x => -anchoredStream hg j x
        (∀ h : ℕ → SmoothStream d, Approximates h k →
          ∃ wSeq : ℕ → H1Pair d, (∀ n, IsSmoothResolvent (h n) nu lam f (wSeq n)) ∧
            Tendsto wSeq atTop (𝓝 w)) ∧
        (∀ r, IsFluxLimit k nu lam f r (Y j r) ∧ IsBalance nu lam f w r (Y j r)) ∧
        Tendsto (fun r : PosReal => Y j r / r.1) rightZero (𝓝 0) := by
  refine ⟨fun h => existsUnique_isSmoothResolvent h nu lam f,
    fun h w hw r => ⟨(smooth d _hd h nu lam f w hw r).1,
      (smooth d _hd h nu lam f w hw r).2.1, ?_⟩,
    modelFlux_balance smooth res _hd hg nu lam f⟩
  exact isBalance_of_translatedBalance (by omega) hw.1 (isSmoothResolvent_energy h nu lam f w hw).2.1
    (smooth d _hd h nu lam f w hw r).2.2

/-- Lemma 12.1. The smooth flux has an approximation-independent limit
and satisfies the balance with the unshifted gradient and the translated scalar. -/
theorem twoPointBalanceTranslated (smooth : smoothBalanceStmt) (res : Interfaces.Energyform.dissResolventStmt) : twoPointBalanceStmt := by
  intro d hd γ hg lam ν f k
  obtain ⟨Y, _, hY⟩ := modelFlux_translated smooth res hd hg ν lam f
  let j := Gauge.negateOmegaReg k
  obtain ⟨w, ⟨hw, hconv, hflux, hsmall⟩, _⟩ := hY j
  have he : (fun x => -anchoredStream hg j x) = anchoredStream hg k := by
    rw [show j = Gauge.negateOmegaReg k from rfl, anchoredStream_negate]
    exact funext fun x => neg_neg _
  rw [he] at hconv hflux
  exact ⟨fun h => existsUnique_isSmoothResolvent h ν lam f,
    fun a v hv r => ⟨(smooth d hd a ν lam f v hv r).1, (smooth d hd a ν lam f v hv r).2.1⟩,
    w, Y j, hw, hconv, hflux, hsmall⟩

open Set ProbabilityTheory
private theorem eventGraph_signed_core {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {R : Set (ShellSequence d)} (hRm : MeasurableSet R) (hRf : P.toMeasure R = 1) :
    let neg := ShellField.negateSequence (d := d)
    let B := R ∩ neg ⁻¹' R
    SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 := by
  intro neg B
  have hn (j : ShellSequence d) : neg (neg j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [neg, ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  have hnm := ShellField.measurable_negateSequence (d := d) hRm
  have hnf := ((Shell.measurePreserving_negate hP).measure_preimage
    hRm.nullMeasurableSet).trans hRf
  have hBm : MeasurableSet B := hRm.inter hnm
  refine ⟨fun j => ?_, hBm, (prob_compl_eq_zero_iff hBm).mp ?_⟩
  · change (neg j ∈ R ∧ neg (neg j) ∈ R) ↔ (j ∈ R ∧ neg j ∈ R)
    rw [hn, and_comm]
  · change P.toMeasure (R ∩ neg ⁻¹' R)ᶜ = 0
    rw [compl_inter]
    exact measure_union_null ((prob_compl_eq_zero_iff hRm).mpr hRf)
      ((prob_compl_eq_zero_iff hnm).mpr hnf)

/-- Theorem 12.2 and Theorem 1.5, including the joint limit at varying radii. -/
theorem yaglomGlobal (_smooth : smoothBalanceStmt) (res : Interfaces.Energyform.dissResolventStmt)
    (stationary : Interfaces.Coverage.resolventDissipationStmt)
    (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar)
    (invariance : Interfaces.Invariance.dissInvarianceIiStmt)
    (dissipation : Interfaces.Scalar.dissipationIiStmt)
    (balance : twoPointBalanceStmt) :
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
      ∀ (viscous : OmegaReg d gamma → PosReal → Vec d → PathLaw d),
        (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
      ∀ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
        (L : A → Vec d → PathLaw d), IsInviscidLimitFamily P viscous A hAreg L →
      ∃ (B : Set (ShellSequence d)), B ⊆ A ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
        ∀ j ∈ B, ∀ k : A, (k.1 = j ∨ k.1 = ShellField.negateSequence j) →
          ∀ lam : PosReal, ∀ f : WholeL2 d, f ≠ 0 →
          ∃ (u : WholeL2 d) (w : PosReal → H1Pair d) (Y : PosReal → PosReal → ℝ),
            HasPathGeneratorValue (L k) ⊤ u (lam.1 • u - f) ∧
            (∀ u' : WholeL2 d, HasPathGeneratorValue (L k) ⊤ u' (lam.1 • u' - f) → u' = u) ∧
            (∀ nu, IsWholeSpaceWeakResolvent hg ⟨k.1, hAreg k.2⟩ nu lam.1 f (w nu)) ∧
            (∀ nu r, IsFluxLimit (fun x => -anchoredStream hg ⟨k.1, hAreg k.2⟩ x) nu lam f r (Y nu r)) ∧
            let D := totalDissipation u (lam.1 • u - f)
            let V := occupationVariance (L k) lam f
            Integrable (fun x => f x * u x) ∧ Integrable (fun x => u x * (lam.1 • u - f) x) ∧
            (∀ᵐ x ∂volume,
              (∀ᵐ p : ContinuousPath (Vec d) ∂(L k x).toMeasure,
                IntegrableOn (fun t : ℝ => Real.exp (-lam.1 * t) * f (p t.toNNReal)) (Set.Ici 0)) ∧
              Integrable (occupationIntegral Set.univ lam.1 (⇑f)) (L k x).toMeasure ∧
              Integrable (fun p => (occupationIntegral Set.univ lam.1 (⇑f) p)^2)
                (L k x).toMeasure) ∧
            Integrable V ∧ D = scalarProduct (⇑f) (⇑u) - lam.1 * ‖u‖^2 ∧
            Tendsto (fun nu => nu.1 * ‖(w nu).2‖^2) rightZero (𝓝 D) ∧
            D = lam.1 * (∫ x, V x) ∧ 0 < D ∧
            (∃ Y0 : PosReal → ℝ, (∀ r, Tendsto (fun nu => Y nu r) rightZero (𝓝 (Y0 r))) ∧
              Tendsto (fun r => Y0 r / r.1) rightZero (𝓝 (-(4 / (d : ℝ)) * D))) ∧
            ∀ R : PosReal → PosReal, Tendsto R rightZero rightZero →
              Tendsto (fun nu => (R nu).1 / Real.sqrt nu.1) rightZero atTop →
              Tendsto (fun nu => Y nu (R nu) / (R nu).1) rightZero (𝓝 (-(4 / (d : ℝ)) * D)) := by
  obtain ⟨g, hs⟩ := stationary d _hd cstar _hcstar
  refine ⟨g, ?_⟩
  intro gamma hgamma P hP hg viscous hviscous A hAreg L hL
  obtain ⟨B, hBA, hm, hp, _, hB⟩ := hs gamma hgamma P hP viscous hviscous A hAreg L hL
  obtain ⟨hsign, hmeas, hfull⟩ := eventGraph_signed_core hP hm hp
  refine ⟨B ∩ (ShellField.negateSequence (d := d)) ⁻¹' B, fun _ hj => hBA hj.1, hsign, hmeas, hfull, ?_⟩
  intro j hj k hk lam f hf
  obtain ⟨u, w, Y, hu, huniq, hw, hY, hfu, huv, hD, henergy, ⟨Y0, hY0, _, hsmall⟩, hdiag⟩ :=
    yaglom_global_pointwise res _hd hg P viscous hviscous hAreg L hL k lam f invariance dissipation balance
  obtain ⟨hfib, _, _, hvar, m, W, _, hweak, hlimit, heq, hpos⟩ :=
    hB j hj.1 k hk lam.1 lam.2 f hf
  let : rightZero.NeBot := rightZero_neBot
  have hsame (nu : PosReal) : w nu = W nu :=
    (res.1 d _hd gamma hg ⟨k.1, hAreg k.2⟩ nu lam.1 lam.2 f).unique (hw nu) (hweak nu)
  have he := tendsto_nhds_unique
    (henergy.congr (fun nu => congrArg (fun q : H1Pair d => nu.1 * ‖q.2‖^2) (hsame nu))) hlimit
  have hv := he.trans heq
  exact ⟨u, w, Y, hu, huniq, hw, hY, hfu, huv, hfib, hvar, hD, henergy, hv, hv.symm ▸ hpos,
    ⟨Y0, hY0, hsmall⟩, hdiag⟩

end SpontaneousStochasticity.Deductions.Balance
