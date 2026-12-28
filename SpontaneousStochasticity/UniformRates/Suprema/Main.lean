module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Suprema.Evaluation
import SpontaneousStochasticity.UniformRates.Suprema.HalfSize
import SpontaneousStochasticity.UniformRates.Suprema.Pairings
import SpontaneousStochasticity.UniformRates.Suprema.Reduction

/-! # Joint measurability of the random suprema in Propositions 2.5 and 7.3 -/

public section

namespace SpontaneousStochasticity.UniformRates

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open scoped ENNReal

namespace Suprema

variable {d : ℕ} {Q : Set (Vec d)}

private theorem fixed_endpoints {X : Type*} [MeasurableSpace X]
    (V W : X → UnitLoad Q → C(closure Q, ℝ))
    (hm : ∀ f x, Measurable (fun j => V j f x - W j f x))
    (hc : ∀ j x, Continuous (fun f => V j f x - W j f x)) :
    Measurable (fun j => ⨆ f, ⨆ x, ENNReal.ofReal |V j f x - W j f x|) := by
  let : SecondCountableTopology (UnitLoad Q) := unitLoad_secondCountable Q
  apply measurable_sup
  · intro f
    refine measurable_sup (fun x => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (hm f x))) fun j => ?_
    exact (ENNReal.continuous_ofReal.comp
      ((V j f).continuous.sub (W j f).continuous).abs).lowerSemicontinuous
  · intro j
    exact lowerSemicontinuous_iSup fun x =>
      (ENNReal.continuous_ofReal.comp (hc j x).abs).lowerSemicontinuous

variable [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)

private theorem load_continuous (h : cubeHolderStmt) (j : ShellSequence d) (b : Bool)
    (ν : Ioi (0 : ℝ)) (x : closure (openCube (0 : Vec d) 3)) :
    Continuous (fun f => unitRep hd hg j b ν f x) := by
  let Q := openCube (0 : Vec d) 3
  let V (p : (Ioi (0 : ℝ) × UnitLoad Q) × closure Q) := unitRep hd hg j b p.1.1 p.1.2 p.2
  let F (f : UnitLoad Q) := ((ν, f), x)
  have hc : Continuous V := unitRep_continuous hd hg h j b
  have hp : Continuous F := (continuous_const.prodMk continuous_id).prodMk continuous_const
  change Continuous (V ∘ F)
  exact hc.comp hp

private theorem viscosity_continuous (h : cubeHolderStmt) (j : ShellSequence d) (b : Bool)
    (f : UnitLoad (openCube (0 : Vec d) 3)) (x : closure (openCube (0 : Vec d) 3)) :
    Continuous (fun ν => unitRep hd hg j b ν f x) := by
  let Q := openCube (0 : Vec d) 3
  let V (p : (Ioi (0 : ℝ) × UnitLoad Q) × closure Q) := unitRep hd hg j b p.1.1 p.1.2 p.2
  let F (ν : Ioi (0 : ℝ)) := ((ν, f), x)
  have hc : Continuous V := unitRep_continuous hd hg h j b
  have hp : Continuous F := (continuous_id.prodMk continuous_const).prodMk continuous_const
  change Continuous (V ∘ F)
  exact hc.comp hp

/-- The envelope of Proposition 7.3 is jointly measurable before integration
in logarithmic viscosity. Each sign and load is fixed through both size terms. -/
theorem holderEnvelope_measurable (h : cubeHolderStmt) :
    Measurable (fun p : ShellSequence d × Ioi (0 : ℝ) => holderEnvelope hd hg p.2 p.1) := by
  let Q := openCube (0 : Vec d) 3
  let : SecondCountableTopology (UnitLoad Q) := unitLoad_secondCountable Q
  let G (p : ShellSequence d × Ioi (0 : ℝ)) :=
    ⨆ b, ⨆ f, halfSize (unitRep hd hg p.1 b p.2 f)
  suffices hG : Measurable G from (measurable_const (a := (1 : ℝ≥0∞))).add hG
  unfold G
  refine Measurable.iSup fun b : Bool => ?_
  apply measurable_sup
  · intro f
    exact halfSize_measurable (fun p : ShellSequence d × Ioi (0 : ℝ) =>
      unitRep hd hg p.1 b p.2 f) (unitRep_measurable hd hg b f)
  · intro p
    exact halfSize_lowerSemicontinuous (unitRep hd hg p.1 b p.2)
      (load_continuous hd hg h p.1 b p.2)

private theorem dyadic_test (h : cubeHolderStmt) (s t : Ioi (0 : ℝ)) (b : Bool) :
    Measurable (fun j : ShellSequence d => ⨆ f, ⨆ x, ENNReal.ofReal
      |unitRep hd hg j b s f x - unitRep hd hg j b t f x|) := by
  refine fixed_endpoints (fun j => unitRep hd hg j b s) (fun j => unitRep hd hg j b t)
    ?_ (fun j x => (load_continuous hd hg h j b s x).sub (load_continuous hd hg h j b t x))
  intro f x
  have hm (ν : Ioi (0 : ℝ)) : Measurable (fun j : ShellSequence d => unitRep hd hg j b ν f x) := by
    let V (p : ShellSequence d × Ioi (0 : ℝ)) := unitRep hd hg p.1 b p.2 f x
    have hv : Measurable V := unitRep_measurable hd hg b f x
    change Measurable (V ∘ fun j => (j, ν))
    exact hv.comp (measurable_id.prodMk measurable_const)
  exact (hm s).sub (hm t)

/-- The dyadic oscillation of Proposition 7.3 uses all loads, both signs
and both endpoints of the closed viscosity interval. -/
theorem dyadicOscillation_measurable (h : cubeHolderStmt) (a : Ioi (0 : ℝ)) :
    Measurable (dyadicOscillation hd hg a) := by
  refine measurable_square (fun s : Ioi (0 : ℝ) => s.1 ∈ Icc (a.1 / 2) a.1)
    (fun j s t => ⨆ b, ⨆ f, ⨆ x, ENNReal.ofReal
      |unitRep hd hg j b s f x - unitRep hd hg j b t f x|)
    (fun s t => Measurable.iSup (dyadic_test hd hg h s t)) ?_
  intro j
  refine lowerSemicontinuous_iSup fun b => lowerSemicontinuous_iSup fun f =>
    lowerSemicontinuous_iSup fun x => ?_
  have hc := viscosity_continuous hd hg h j b f x
  exact (ENNReal.continuous_ofReal.comp
    ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs).lowerSemicontinuous

end Suprema

/-- Countable reduction for Propositions 2.5 and 7.3. The gradient pairing
and the Hölder envelope are jointly measurable in sample and viscosity.
Both operator oscillations are measurable for every upper endpoint. -/
theorem supremaMeasurable (h : cubeHolderStmt) : supremaMeasurableStmt := by
  intro d _ hd γ hg
  exact ⟨fun M lam => ⟨Suprema.gradientSup_measurable hg M lam,
    Suprema.resolventSup_measurable hg M lam⟩,
    Suprema.holderEnvelope_measurable hd hg h, Suprema.dyadicOscillation_measurable hd hg h⟩

end SpontaneousStochasticity.UniformRates
