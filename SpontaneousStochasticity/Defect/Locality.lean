module

public import SpontaneousStochasticity.Grad.SkewCoefficientLaw
public import Homogenization.Book.Ch04.RestrictionObservable
import Homogenization.Probability.RegCoeffField.Endomorphisms
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-! # Restriction observables on the shell probability space -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book.Ch04 MeasureTheory ProbabilityTheory

variable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

/-- The restriction of the regular coefficient is measurable for the
evaluation σ-algebra of the skew realization on the observation set. -/
theorem finiteCutoff_measurable_restriction (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {U : Set (Vec d)} (hU : MeasurableSet U) :
    @Measurable _ _ (Blocks.skewRestrictionSigma κ U) _
      (fun ω : ShellSequence d => restrictReg U hU
        (Grad.skewRegCoeff ν (Grad.shellSkewContinuous hκ.2.1 ω))) := by
  classical
  let : MeasurableSpace (ShellSequence d) := Blocks.skewRestrictionSigma κ U
  let a (ω : ShellSequence d) := Grad.skewRegCoeff ν (Grad.shellSkewContinuous hκ.2.1 ω)
  have hres : Measurable (fun (ω : ShellSequence d) (x : U) => κ ω x.1) :=
    comap_measurable (m := MeasurableSpace.pi) _
  have heval (x : U) : Measurable (fun ω : ShellSequence d => κ ω x.1) :=
    (measurable_pi_apply x).comp hres
  have hentry (x : U) (i j : Fin d) : Measurable (fun ω : ShellSequence d => a ω x.1 i j) :=
    measurable_const.add ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (heval x)))
  apply measurable_into_regCoeffField'
  · intro y i j
    by_cases hy : y ∈ U
    · simpa only [restrictReg_apply_entry, Set.indicator_of_mem hy] using hentry ⟨y, hy⟩ i j
    · simpa only [restrictReg_apply_entry, Set.indicator_of_notMem hy] using
        (measurable_const : Measurable (fun _ : ShellSequence d => (0 : ℝ)))
  · intro i j φ hφ
    let e : U × ShellSequence d → Vec d × ShellSequence d := Prod.map Subtype.val id
    have he : MeasurableEmbedding e :=
      (MeasurableEmbedding.subtype_coe hU).prodMap MeasurableEmbedding.id
    let g (p : U × ShellSequence d) := a p.2 p.1.1 i j
    have hg : Measurable g :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω => (continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_const.add (hκ.2.1 ω)).comp continuous_subtype_val)))
        (fun x => hentry x i j)
    have hF : Measurable (fun p : Vec d × ShellSequence d => restrictReg U hU (a p.2) p.1 i j) := by
      convert he.measurable_extend hg (measurable_const (a := (0 : ℝ))) using 1
      ext p
      rw [restrictReg_apply_entry]
      by_cases hp : p.1 ∈ U
      · rw [Set.indicator_of_mem hp]
        exact (he.injective.extend_apply g (fun _ => 0) (⟨p.1, hp⟩, p.2)).symm
      · rw [Set.indicator_of_notMem hp, Function.extend_apply' _ _ _]
        rintro ⟨x, hx⟩
        exact hp (congrArg Prod.fst hx ▸ x.1.2)
    have hSwap := hF.comp measurable_swap
    have hprod : Measurable (fun p : ShellSequence d × Vec d =>
        restrictReg U hU (a p.1) p.2 i j * φ p.2) :=
      hSwap.mul (hφ.1.comp measurable_snd)
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable

/-- A restriction-local observable of the regular field is local for the
original point evaluations of the stationary skew field. -/
theorem finiteCutoff_measurable_localObservable (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {U : Set (Vec d)} (hU : MeasurableSet U)
    {β : Type*} [MeasurableSpace β] {F : RegCoeffField d → β}
    (hF : IsRestrictionLocalRandomVariable U hU F) :
    @Measurable _ _ (Blocks.skewRestrictionSigma κ U) _
      (fun ω : ShellSequence d => F (Grad.skewRegCoeff ν (Grad.shellSkewContinuous hκ.2.1 ω))) := by
  have ha := finiteCutoff_measurable_restriction hκ ν hU
  have hb : @Measurable _ _ (Blocks.skewRestrictionSigma κ U) (RestrictionSigmaR U hU)
      (fun ω : ShellSequence d => Grad.skewRegCoeff ν (Grad.shellSkewContinuous hκ.2.1 ω)) := by
    rw [RestrictionSigmaR, measurable_comap_iff]
    exact ha
  exact hF.comp hb

end SpontaneousStochasticity.Defect
