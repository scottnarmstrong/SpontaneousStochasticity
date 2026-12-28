module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.Sobolev.PotentialSolenoidalCubeBridge
public import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
public import Homogenization.Book.Ch03.ABK26.LocalCoarseGrainingDefinitions

/-! # The weak equation and its trace in centered coordinates -/

public section

namespace SpontaneousStochasticity.Radial

open Homogenization MeasureTheory ZeroTraceNegativeNorm
open Algsuperdiff.Section4.Support Homogenization.Book.Ch03.ABK26

/-- Translating the solution, coefficient and divergence load into centered
coordinates preserves the weak equation with the source sign. -/
theorem radial_untranslate_weak {d : ℕ} (z : Vec d) (k : ℤ) (A : CoeffField d)
    (w : H1Function (openCube z ((3 : ℝ) ^ k))) (g : Vec d → Vec d)
    (hw : IsDivFormWeakSolutionOn A _ w g) :
    let w₀ := (w.castDomain (openCube_eq_translateSet_originCube z k)).untranslate z
    IsDivFormWeakSolutionOn (fun x => A (x + z)) (openCubeSet (originCube d k)) w₀
      (fun x => g (x + z)) := by
  intro w₀ φ
  let φz := (φ.translate z).castDomain (openCube_eq_translateSet_originCube z k).symm
  have hφ (x : Vec d) : φz.toH1Function.grad (x + z) = φ.toH1Function.grad x := by
    simp only [φz, H10Function.castDomain_toH1Function_grad, H10Function.translate_toH1Function,
      H1Function.translate_grad, add_sub_cancel_right]
  have he := hw φz
  change (∫ x in openCube z ((3 : ℝ) ^ k), _) = - (∫ x in openCube z ((3 : ℝ) ^ k), _) at he
  rw [congrArg volume.restrict (openCube_eq_translateSet_originCube z k),
    ← setIntegral_comp_addRight_translateSet,
    ← setIntegral_comp_addRight_translateSet] at he
  simpa only [hφ, w₀, H1Function.untranslate_grad, H1Function.grad_castDomain] using he

/-- A zero-trace difference is preserved by translating both functions and
the zero-trace witness. -/
theorem radial_untranslate_sameTrace {d : ℕ} (z : Vec d) (k : ℤ)
    (w v : H1Function (openCube z ((3 : ℝ) ^ k)))
    (htrace : ∃ u : H10Function (openCube z ((3 : ℝ) ^ k)),
      u.toH1Function.toFun =ᵐ[volumeMeasureOn (openCube z ((3 : ℝ) ^ k))]
        fun x => w.toFun x - v.toFun x) :
    let hQ := openCube_eq_translateSet_originCube z k
    HasH10Difference (originCube d k) ((w.castDomain hQ).untranslate z) ((v.castDomain hQ).untranslate z) := by
  intro hQ
  obtain ⟨u, hu⟩ := htrace
  refine ⟨(u.castDomain hQ).untranslate z, ?_⟩
  have hmap := measurePreserving_addRight_restrict_translateSet z (openCubeSet (originCube d k))
  rw [← hQ] at hmap
  have hpull := hu.comp_tendsto hmap.quasiMeasurePreserving.tendsto_ae
  change (fun x => ((u.castDomain hQ).untranslate z).toH1Function.toFun x) =ᵐ[_] _
  simp only [H10Function.untranslate_toH1Function, H1Function.untranslate_toFun,
    H10Function.castDomain_toH1Function_toFun, H1Function.toFun_castDomain]
  exact hpull

end SpontaneousStochasticity.Radial
