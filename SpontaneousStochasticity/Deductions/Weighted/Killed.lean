module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import SpontaneousStochasticity.Deductions.Weighted.Local
import SpontaneousStochasticity.Deductions.Weighted.Continuity
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! # The Dirichlet identity by approximation of the load -/

public section

namespace SpontaneousStochasticity.Deductions.Weighted

open Homogenization MeasureTheory Filter Set DivergenceFormProcess.Form Resolvent
open PathResults ZeroTraceSobolev
open scoped ENNReal Topology BoundedContinuousFunction

variable {d : ℕ} [NeZero d] {Q : Set (Vec d)} {ν lam : ℝ} {k : CoeffField d}
  {W η : Vec d → ℝ}

/-- The Dirichlet identity of Lemma 8.6 for every square-integrable load
and every representative solving the weak equation. -/
theorem killed_formula (hQ : IsOpenBoundedConvexDomain Q)
    (hν : 0 < ν) (hlam : 0 < lam) (hk : ∀ x, matTranspose (k x) = -k x)
    (hkc : Continuous k) (hη : MemLp η ∞ (volume.restrict Q))
    (hpos : ∀ᵐ x ∂volume.restrict Q, 0 ≤ η x)
    (hW : represents Q ν (2 * lam) (-k) η W) (f : ScalarL2 Q) :
    let solution := fun v : H10Function Q =>
      IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
        (fun x => f x - lam * v.toH1Function.toFun x) v.toH1Function
    (∃ v, solution v) ∧ ∀ v, solution v →
      weightedFormula Q ν W η f v.toH1Function.toFun v.toH1Function.grad true := by
  obtain ⟨_, hA⟩ := killed_exists_viscous_ellipticity hQ hν hk hkc.continuousOn
  let R := killedResolventLinear hQ hν hlam.le hA
  let classes (g : ScalarL2 Q) : ScalarL2 Q × ScalarL2 Q × HilbertVectorL2 Q :=
    (g, toL2 (R g), gradient (R g))
  have hclasses : Continuous classes :=
    continuous_id.prodMk ((toL2.continuous.comp R.continuous).prodMk
      (gradient.continuous.comp R.continuous))
  have hw := weight_memLp hQ hν hlam hk hη hW
  have bridge (g : ScalarL2 Q) (v : H10Function Q) (hv : ofH10Function v = R g) :
      weightedFormula Q ν W η g v.toH1Function.toFun v.toH1Function.grad true ↔
        energyBalance ν hw hη (classes g) = 0 := by
    have hu : (⇑(classes g).2.1) =ᵐ[volume.restrict Q] v.toH1Function.toFun := by
      change (⇑(toL2 (R g))) =ᵐ[volume.restrict Q] v.toH1Function.toFun
      rw [← hv, toL2_ofH10Function]
      exact v.toH1Function.coeFn_toScalarL2
    have hD : (⇑(classes g).2.2) =ᵐ[volume.restrict Q]
        hilbertifyVecField v.toH1Function.grad := by
      change (⇑(gradient (R g))) =ᵐ[volume.restrict Q] hilbertifyVecField v.toH1Function.grad
      rw [← hv, gradient_ofH10Function]
      exact v.toH1Function.coeFn_gradToHilbertVectorL2
    exact formula_iff_balance ν hw hη (p := classes g) EventuallyEq.rfl hu hD true
  obtain ⟨v, _, hv⟩ := killedResolventLinear_exists_lift hQ hν hlam.le hA f
  refine ⟨⟨v, hv⟩, fun u hu => ?_⟩
  have hclass : ofH10Function u = R f :=
    (killedResolventLinear_weak_iff hQ hν hlam.le hA f _).mp ((killed_weak_lift_iff hQ f u).mpr hu)
  apply (bridge f u hclass).mpr
  obtain ⟨F, hF, hsmooth⟩ := exists_smooth_loads f
  have hbounded (n : ℕ) : energyBalance ν hw hη (classes (F n)) = 0 := by
    obtain ⟨g, hg, hgc, hgs⟩ := hsmooth n
    let B : Vec d →ᵇ ℝ := ofCompactSupport g hgs.continuous hgc
    have hgTop : MemLp (⇑(F n)) ∞ (volume.restrict Q) :=
      (memLp_top_of_bound B.continuous.measurable.aestronglyMeasurable ‖B‖
        (Eventually.of_forall B.norm_coe_le_norm)).ae_eq hg.symm
    obtain ⟨v, hvClass, hvEq⟩ := killedResolventLinear_exists_lift hQ hν hlam.le hA (F n)
    have hvTop := (killedWeak_linf_norm hQ hν hlam (Eventually.of_forall hk) v hvEq hgTop).1
    exact (bridge (F n) v hvClass).mp (bounded_formula hQ hν hlam hk hkc hη hpos hW
      (Lp.memLp (F n)) v.toH1Function hvEq hvTop true (fun _ => ⟨v, rfl⟩))
  have hlim := ((continuous_energyBalance ν hw hη).tendsto (classes f)).comp
    ((hclasses.tendsto f).comp hF)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hbounded n).symm)

end SpontaneousStochasticity.Deductions.Weighted
