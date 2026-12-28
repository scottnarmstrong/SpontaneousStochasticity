module

public import SpontaneousStochasticity.LocalBlock.HarmonicBoundary
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorDatum

/-! # The maximum principle for oscillation about a common constant -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support

/-- A common constant can be subtracted from the solution and its
harmonic replacement without changing the trace difference. -/
theorem localBlock_ae_oscillation_le_harmonicReplacement {d : ℕ} [NeZero d] {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v w : H1Function U) (c M : ℝ)
    (hv : IsWeaklyHarmonicOn U v)
    (hmatch : ∃ η : H10Function U,
      η.toH1Function.toFun =ᵐ[volumeMeasureOn U] fun x => w.toFun x - v.toFun x)
    (hw : ∀ᵐ x ∂volumeMeasureOn U, |w.toFun x - c| ≤ M) :
    ∀ᵐ x ∂volumeMeasureOn U, |v.toFun x - c| ≤ M := by
  let G := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU
    (contDiff_const : ContDiff ℝ 1 fun _ : Vec d => c)
  have hc (x : Vec d) : G.toFun x = c := rfl
  have hcg (x : Vec d) : G.grad x = 0 := by
    funext i
    change (fderiv ℝ (fun _ : Vec d => c) x) (basisVec i) = 0
    rw [fderiv_fun_const]
    rfl
  have hv' : IsWeaklyHarmonicOn U (v - G) := by
    intro t
    simpa only [H1Function.sub_grad, Pi.sub_apply, hcg, sub_zero] using hv t
  obtain ⟨η, hη⟩ := hmatch
  have htrace : ∃ η : H10Function U, η.toH1Function.toFun =ᵐ[volumeMeasureOn U]
      fun x => (v - G).toFun x - (w - G).toFun x := by
    refine ⟨-η, ?_⟩
    filter_upwards [hη] with x hx
    change (-η.toH1Function).toFun x = _
    simp only [H1Function.neg_toFun, hx, H1Function.sub_toFun, hc]
    ring
  have hw' : ∀ᵐ x ∂volumeMeasureOn U, |(w - G).toFun x| ≤ M := by
    simpa only [H1Function.sub_toFun, Pi.sub_apply, hc] using hw
  simpa only [H1Function.sub_toFun, Pi.sub_apply, hc] using
    localBlock_ae_abs_le_harmonicReplacement hU (v - G) (w - G) M hv' htrace hw'

end SpontaneousStochasticity.LocalBlock
