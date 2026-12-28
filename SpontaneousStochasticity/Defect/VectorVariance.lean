module

public import SpontaneousStochasticity.Defect.Variance
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # Squared vector fluctuations of the finite-range tile average -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization MeasureTheory

/-- Apply the scalar variance bound to the coordinate functions of a
locally observable vector. The palette factor stays the same. -/
theorem finiteCutoff_centered_tile_vector_sq {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {r t : ℤ}
    (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r)) (hrt : r ≤ t)
    (T : Finset (TriadicCube d)) (hT : ∀ R ∈ T, R.scale = t)
    (X : TriadicCube d → ShellSequence d → Vec d)
    (hlocal : ∀ R ∈ T, ∃ Y : ShellSequence d → Vec d,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧
      X R =ᵐ[P.toMeasure] Y)
    (hLp : ∀ R ∈ T, MemLp (X R) 2 P.toMeasure) :
    let f := fun ω => vecNormSq (∑ R ∈ T, (X R ω - ∫ w, X R w ∂P.toMeasure))
    Integrable f P.toMeasure ∧
      (∫ ω, f ω ∂P.toMeasure) ≤
        ((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d *
          ∑ R ∈ T, ∫ ω, vecNormSq (X R ω) ∂P.toMeasure := by
  intro f
  let V (i : Fin d) (R : TriadicCube d) (ω : ShellSequence d) := X R ω i
  have hscalar (i : Fin d) := finiteCutoff_centered_tile_sum_sq hκ hrt T hT (V i)
    (fun R hR => by
      obtain ⟨Y, hY, he⟩ := hlocal R hR
      exact ⟨fun ω => Y ω i, (measurable_pi_apply i).comp hY,
        he.mono (fun _ hw => congrFun hw i)⟩)
    (fun R hR => (hLp R hR).eval i)
  let g (i : Fin d) (ω : ShellSequence d) :=
    (∑ R ∈ T, (V i R ω - ∫ w, V i R w ∂P.toMeasure)) ^ 2
  have hg (i : Fin d) : Integrable (g i) P.toMeasure := (hscalar i).1
  have hf : f = fun ω => ∑ i : Fin d, g i ω := by
    funext ω
    unfold f vecNormSq vecDot
    refine Finset.sum_congr rfl fun i _ => ?_
    have he (R : TriadicCube d) (hR : R ∈ T) :
        (∫ w, X R w ∂P.toMeasure) i = ∫ w, V i R w ∂P.toMeasure :=
      eval_integral (fun k => ((hLp R hR).eval k).integrable (by norm_num)) i
    simp only [Finset.sum_apply, Pi.sub_apply, sq, g, V]
    rw [Finset.sum_congr rfl (fun R hR => congrArg (fun z => X R ω i - z) (he R hR))]
  rw [hf]
  refine ⟨integrable_finsetSum _ (fun i _ => hg i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hg i)]
  refine (Finset.sum_le_sum (fun i _ => (hscalar i).2)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun R hR => ?_
  have hRi (i : Fin d) : Integrable (fun ω => V i R ω ^ 2) P.toMeasure :=
    ((hLp R hR).eval i).integrable_sq
  rw [← integral_finsetSum _ (fun i _ => hRi i)]
  congr 1
  funext ω
  simp only [vecNormSq, vecDot, V, sq]

end SpontaneousStochasticity.Defect
