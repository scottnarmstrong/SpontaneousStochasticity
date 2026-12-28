module

public import SpontaneousStochasticity.Viscous.Assembly.Law
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Joint weak Borel measurability of the canonical viscous path laws -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MeasureTheory

variable {d : ℕ} {gamma : ℝ} (hd : 2 ≤ d)
  (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)

/-- The path laws are Borel jointly in the regular sample, the positive
viscosity and the starting point. -/
theorem measurable_viscousPathLaw_joint :
    @Measurable _ _ inferInstance (borel (PathLaw d))
      (fun p : (OmegaReg d gamma × {v : ℝ // 0 < v}) × Vec d =>
        livePathLawFor hd hgamma p.1.1 p.1.2 p.2) := by
  let : MeasurableSpace (PathLaw d) := borel _
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let V := livePathLawFor hd hgamma
  have h := livePathLawFor_constructed hd hgamma
  have hm := measurable_uncurry_of_continuous_of_measurable
    (u := fun ν (p : OmegaReg d gamma × Vec d) => V p.1 ν p.2)
    (fun p => (h.2 p.1).1.comp (continuous_id.prodMk continuous_const)) h.1
  exact hm.comp ((measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

/-- At fixed viscosity, the laws are Borel jointly in the sample and start. -/
theorem measurable_uncurry_viscousPathLaw (nu : {v : ℝ // 0 < v}) :
    @Measurable _ _ inferInstance (borel (PathLaw d))
      (Function.uncurry (fun j : OmegaReg d gamma => livePathLawFor hd hgamma j nu)) :=
  (livePathLawFor_constructed hd hgamma).1 nu

end SpontaneousStochasticity.Viscous
