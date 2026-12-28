module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure

/-! Strong continuity of Lebesgue translations. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization MeasureTheory
open scoped ENNReal

/-- Translations act continuously on each vector-valued whole-space L² class. -/
theorem continuous_translateWholeLp {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (u : Lp F 2 (volume.restrict (Set.univ : Set (Vec d)))) :
    Continuous (fun y : EVec d =>
      Lp.compMeasurePreserving (μ := volume.restrict (Set.univ : Set (Vec d))) (fun x : Vec d => x + WithLp.ofLp y)
        (by simpa only [Measure.restrict_univ] using
          measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)) u) := by
  let g (y : EVec d) : C(Vec d, Vec d) := ⟨fun x => x + WithLp.ofLp y, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : EVec d × Vec d => p.2 + WithLp.ofLp p.1)
    exact continuous_snd.add ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg (fun y => by
    change MeasurePreserving (fun x : Vec d => x + WithLp.ofLp y)
      (volume.restrict (Set.univ : Set (Vec d))) (volume.restrict Set.univ)
    simpa only [Measure.restrict_univ] using
      measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y))
    ENNReal.ofNat_ne_top

/-- The real L² translation orbit is continuous and has constant norm. -/
theorem translateL2_continuous_norm {d : ℕ} (u : WholeL2 d) :
    let T := fun y : EVec d => Lp.compMeasurePreserving (μ := volume.restrict (Set.univ : Set (Vec d)))
      (fun x : Vec d => x + WithLp.ofLp y)
      (by simpa only [Measure.restrict_univ] using
        measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)) u
    Continuous T ∧ ∀ y, ‖T y‖ = ‖u‖ :=
  ⟨continuous_translateWholeLp u, fun _ => Lp.norm_compMeasurePreserving u _⟩

end SpontaneousStochasticity.Yaglom
