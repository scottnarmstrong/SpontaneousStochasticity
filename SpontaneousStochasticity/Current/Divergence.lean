module

public import SpontaneousStochasticity.Interfaces.Current
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Negative divergence of a distributional current limit -/

public section

namespace SpontaneousStochasticity.Current

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped Distributions Topology

private theorem current_test_memLp {d : ℕ} {Q : Opens (Vec d)} (phi : 𝓓(Q, ℝ))
    (U : Set (Vec d)) : MemLp (⇑phi) 2 (volume.restrict U) :=
  phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport

/-- Distributional convergence of the zero-extended currents identifies the
negative divergence in the cube with the weak source limit. -/
theorem current_limit_negativeDivergence {d : ℕ} {Q : Opens (Vec d)}
    {trial : ℕ → DirichletTrial Q} {J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ)}
    {w : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))}
    (hJ : IsCurrentLimit trial J)
    (hw : ∀ f : Lp ℝ 2 (volume.restrict (Q : Set (Vec d))),
      Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * f x)
        atTop (𝓝 (∫ x in (Q : Set (Vec d)), w x * f x)))
    (phi : 𝓓(Q, ℝ)) :
    (∑ i : Fin d, J i (TestFunction.lineDerivCLM ℝ (basisVec i)
      ⟨⇑phi, phi.contDiff, phi.hasCompactSupport, Set.subset_univ _⟩)) =
      ∫ x in (Q : Set (Vec d)), w x * phi x := by
  let phiGlobal : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨⇑phi, phi.contDiff, phi.hasCompactSupport, Set.subset_univ _⟩
  let psi (i : Fin d) : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    TestFunction.lineDerivCLM ℝ (basisVec i) phiGlobal
  let mu := volume.restrict (Q : Set (Vec d))
  have hpsi (i : Fin d) (x : Vec d) : psi i x = fderiv ℝ (⇑phi) x (basisVec i) := by
    change TestFunction.lineDerivCLM ℝ (basisVec i) phiGlobal x = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
    exact (phi.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  have htrial (n : ℕ) :
      (∑ i : Fin d, ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi i x) =
        ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * phi x := by
    rw [← integral_finsetSum]
    · simpa only [hpsi] using (trial n).2.2 phi
    · intro i _
      have hj : MemLp (fun x => (trial n).2.1.1 x i) 2 mu :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp (trial n).2.1.1
      exact hj.integrable_mul (current_test_memLp (psi i) Q)
  have hSum := tendsto_finsetSum Finset.univ (fun i _ => hJ i (psi i))
  have hPhi := current_test_memLp phi Q
  have hSource : Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.2 x * phi x)
      atTop (𝓝 (∫ x in (Q : Set (Vec d)), w x * phi x)) := by
    have hPair (g : Lp ℝ 2 (volume.restrict (Q : Set (Vec d)))) :
        (∫ x in (Q : Set (Vec d)), g x * hPhi.toLp phi x) =
          ∫ x in (Q : Set (Vec d)), g x * phi x :=
      integral_congr_ae (hPhi.coeFn_toLp.mono fun x hx => congrArg (g x * ·) hx)
    simpa only [hPair] using hw (hPhi.toLp phi)
  exact tendsto_nhds_unique (by simpa only [htrial] using hSum) hSource

end SpontaneousStochasticity.Current
