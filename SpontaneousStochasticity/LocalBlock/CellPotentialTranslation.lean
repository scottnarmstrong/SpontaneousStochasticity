module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorDatum

/-! # Moving the affine-trace potentials to the physical child cube -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization ZeroTraceNegativeNorm
open Algsuperdiff.Section4.Support Interfaces.Dirmean

/-- Translating the potential and adding the affine offset preserves the
specified affine trace. The gradient is the translate of the original
gradient on the whole representative. -/
theorem localBlock_translateCellPotential {d : ℕ} (j : ℤ) (z : Vec d) (A : CoeffField d)
    (e : Vec d) (w : H1Function (openCubeSet (originCube d j)))
    (hw : isDirichletCellPotential (openCubeSet (originCube d j)) (fun x => A (x + z)) e w) :
    let Q := openCube z ((3 : ℝ) ^ j)
    ∃ r : H1Function Q, isDirichletCellPotential Q A e r ∧
      (∀ x, r.toFun x = w.toFun (x - z) + vecDot e z) ∧
      ∀ x, r.grad x = w.grad (x - z) := by
  intro Q
  let hQ := openCube_eq_translateSet_originCube z j
  let domain := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)
  let c := vecDot e z
  let G := H1Function.ofContDiffOnIsOpenBoundedConvexDomain domain
    (contDiff_const : ContDiff ℝ 1 fun _ : Vec d => c)
  have hc (x : Vec d) : G.toFun x = c := rfl
  have hcg (x : Vec d) : G.grad x = 0 := by
    funext i
    change (fderiv ℝ (fun _ : Vec d => c) x) (basisVec i) = 0
    rw [fderiv_fun_const]
    rfl
  let u := (w.translate z).castDomain hQ.symm
  let r := u + G
  have hf (x : Vec d) : r.toFun x = w.toFun (x - z) + c := by
    simp only [r, u, H1Function.add_toFun, H1Function.toFun_castDomain,
      H1Function.translate_toFun, hc]
  have hg (x : Vec d) : r.grad x = w.grad (x - z) := by
    simp only [r, u, H1Function.add_grad, H1Function.grad_castDomain,
      H1Function.translate_grad, hcg, add_zero]
  refine ⟨r, ⟨?_, ?_⟩, hf, hg⟩
  · obtain ⟨l, hl, hlg, η, hη, hηg⟩ := hw.1
    let l' := (l.translate z).castDomain hQ.symm + G
    let η' := (η.translate z).castDomain hQ.symm
    refine ⟨l', ?_, ?_, η', ?_, ?_⟩
    · intro x
      simp only [l', H1Function.add_toFun, H1Function.toFun_castDomain,
        H1Function.translate_toFun, hc, hl, c]
      rw [← vecDot_add_right, sub_add_cancel]
    · intro x
      simp only [l', H1Function.add_grad, H1Function.grad_castDomain,
        H1Function.translate_grad, hlg, hcg, add_zero]
    · intro x
      rw [hf, hη]
      simp only [l', η', H1Function.add_toFun, H1Function.toFun_castDomain,
        H1Function.translate_toFun, hc, H10Function.castDomain_toH1Function_toFun,
        H10Function.translate_toH1Function]
      ring
    · intro x
      rw [hg, hηg]
      simp only [l', η', H1Function.add_grad, H1Function.grad_castDomain,
        H1Function.translate_grad, hcg, add_zero, H10Function.castDomain_toH1Function_grad,
        H10Function.translate_toH1Function]
  · intro t
    let t₀ := (t.castDomain hQ).untranslate z
    have hh := hw.2 t₀
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hh ⊢
    rw [congrArg volume.restrict hQ, ← setIntegral_comp_addRight_translateSet]
    simp only [hg, add_sub_cancel_right]
    simpa only [t₀, H10Function.untranslate_toH1Function, H1Function.untranslate_grad,
      H10Function.castDomain_toH1Function_grad] using hh

end SpontaneousStochasticity.LocalBlock
