module

public import SpontaneousStochasticity.Radial.Laplace
public import SpontaneousStochasticity.Radial.WeakTranslation

/-! # The prescribed-trace Laplace comparison function on the source cube -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory ZeroTraceNegativeNorm
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay

/-- The existing scalar Dirichlet replacement, translated back to the
physical cube, realizes the load and trace in the radial comparison datum. -/
theorem radial_physical_laplace_replacement {d : ℕ} [NeZero d] (z : Vec d) (k : ℤ)
    {σ : ℝ} (hσ : 0 < σ) (w : H1Function (openCube z ((3 : ℝ) ^ k)))
    {g : Vec d → Vec d} (hg : MemVectorL2 (openCube z ((3 : ℝ) ^ k)) g) :
    let hQ := openCube_eq_translateSet_originCube z k
    let w₀ := (w.castDomain hQ).untranslate z
    let g₀ := fun x => g (x + z)
    let hg₀ : MemVectorL2 (openCubeSet (originCube d k)) g₀ := by
      have hm := measurePreserving_addRight_restrict_translateSet z (openCubeSet (originCube d k))
      rw [← hQ] at hm
      exact hg.comp_measurePreserving hm
    let v₀ := forcedReplacement (scalarComparator hσ) w₀ hg₀.neg
    let v := (v₀.translate z).castDomain hQ.symm
    (∃ η : H10Function (openCube z ((3 : ℝ) ^ k)),
      η.toH1Function.toFun =ᵐ[volumeMeasureOn (openCube z ((3 : ℝ) ^ k))]
        fun x => w.toFun x - v.toFun x) ∧
      IsDivFormWeakSolutionOn (fun _ => scalarMatrix σ) (openCube z ((3 : ℝ) ^ k)) v g := by
  intro hQ w₀ g₀ hg₀ v₀ v
  have hv := (radial_forced_replacement_spec (originCube d k) hσ w₀ hg₀).2
  constructor
  · let η₀ := dirichletCorrector (scalarComparator hσ) w₀ hg₀.neg
    refine ⟨(η₀.translate z).castDomain hQ.symm, Filter.Eventually.of_forall fun x => ?_⟩
    simp only [H10Function.castDomain_toH1Function_toFun, H10Function.translate_toH1Function,
      H1Function.translate_toFun]
    rw [show v.toFun x = v₀.toFun (x - z) by simp only [v, H1Function.toFun_castDomain, H1Function.translate_toFun],
      show w.toFun x = w₀.toFun (x - z) by
        simp only [w₀, H1Function.untranslate_toFun, H1Function.toFun_castDomain, sub_add_cancel]]
    exact dirichletCorrector_toFun_eq_sub (scalarComparator hσ) w₀ hg₀.neg _
  · intro φ
    let φ₀ := (φ.castDomain hQ).untranslate z
    change (∫ x in openCube z ((3 : ℝ) ^ k), _) = -(∫ x in openCube z ((3 : ℝ) ^ k), _)
    rw [congrArg volume.restrict hQ, ← setIntegral_comp_addRight_translateSet,
      ← setIntegral_comp_addRight_translateSet]
    simp only [v, H1Function.grad_castDomain, H1Function.translate_grad, add_sub_cancel_right]
    have he := hv φ₀
    simpa only [φ₀, H10Function.untranslate_toH1Function, H1Function.untranslate_grad,
      H10Function.castDomain_toH1Function_grad, g₀] using he

end SpontaneousStochasticity.Radial
