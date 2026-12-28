module

public import SpontaneousStochasticity.PathResults.Pairing.Operator
import SpontaneousStochasticity.PathResults.Pairing.Integration
import SpontaneousStochasticity.PathResults.Pairing.Cancellation
import SpontaneousStochasticity.PathResults.Pairing.Duality
import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Viscous.Exist.Representative

/-! # The forward identity integrated against a test function -/

public section

namespace SpontaneousStochasticity.PathResults.Pairing

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {z : Vec d} {r a h : ℝ}
  {f g : Wave d} {G : Wave d → Wave d}

private theorem integrate {D E T : Wave d} {P : ℝ → Wave d}
    (ho : IsOpen Q) (he : IntegrableOn E Q) (ht : IntegrableOn T Q) (hp : joint Q h P)
    (hd : ∀ x ∈ Q, D x = (a : ℂ) * E x - (a : ℂ) * T x +
      (a : ℂ)^2 * ∫ s in Ioc 0 h, P s x) :
    IntegrableOn D Q ∧
    (∫ x in Q, D x) = (a : ℂ) * (∫ x in Q, E x) - (a : ℂ) * (∫ x in Q, T x) +
      (a : ℂ)^2 * ∫ s in Ioc 0 h, ∫ x in Q, P s x := by
  have i₁ := he.integrable.const_mul (a : ℂ)
  have i₂ := ht.integrable.const_mul (a : ℂ)
  have i₃ := (joint.space hp).integrable.const_mul ((a : ℂ)^2)
  have eq : D =ᵐ[volume.restrict Q] fun x => (a : ℂ) * E x - (a : ℂ) * T x +
      (a : ℂ)^2 * ∫ s in Ioc 0 h, P s x := (ae_restrict_mem ho.measurableSet).mono hd
  refine ⟨((i₁.sub i₂).add i₃).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_add, integral_sub i₁ i₂,
    integral_const_mul, integral_const_mul, integral_const_mul, joint.swap_integrals hp]
  · exact i₁.sub i₂
  · exact i₃

/-- Multiply the pointwise identity by the test and exchange the order
of integration for the killed evolution of the moving load. -/
theorem forward {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (hr : 0 < r) (hh : 0 < h)
    (ht : smoothTest (openCube z r) g)
    (C : Control (openCube z r) G) (hc : comparisonAtTime z r a h (livePathLawFor hd hg j ν) G f)
    (hi : G (lap (dirichletHeat z r a f 0)) = G (lap f))
    (hw : ∀ t ∈ Icc 0 h, Continuous (lap (dirichletHeat z r a f t)))
    (hz : ContinuousOn (Function.uncurry fun t => G (lap (lap (dirichletHeat z r a f t))))
      (Icc 0 h ×ˢ univ)) :
    let Q := openCube z r
    let L := livePathLawFor hd hg j ν
    let D := killedAt Q L h f - dirichletHeat z r a f h
    let W := fun t => G (lap (dirichletHeat z r a f t))
    let Z := fun t => G (lap (lap (dirichletHeat z r a f t)))
    let P := fun s x => g x * killedAt Q L s (Z (h-s)) x
    IntegrableOn (fun x => g x * D x) Q ∧
    IntegrableOn (fun s => ∫ x in Q, P s x) (Ioc 0 h) ∧
      (∫ x in Q, g x * D x) =
        (a : ℂ) * (∫ x in Q, g x * killedAt Q L h (W 0) x) -
        (a : ℂ) * (∫ x in Q, g x * W h x) +
        (a : ℂ)^2 * ∫ s in Ioc 0 h, ∫ x in Q, P s x := by
  intro Q L D W Z P
  have hL : Measurable L := by
    obtain ⟨_,hk⟩ := (livePathLawFor_isViscousPathFamily hd hg j ν).1
    exact hk.1
  have hp : joint Q h P := joint_killed hL hh ht.1.continuous (back_cont hz)
  have hm := mem_cont z r (hw 0 (left_mem_Icc.mpr hh.le))
  have he := (adjoint hd hg j ν hr h (C.cont _ hm) (C.zero _ hm) ht).1
  have hT : IntegrableOn (fun x => g x * W h x) Q :=
    cube_int z r (ht.1.continuous.mul (C.cont _ (mem_cont z r (hw h (right_mem_Icc.mpr hh.le)))))
  suffices hi' : ∀ x ∈ Q, g x * D x =
      (a : ℂ) * (g x * killedAt Q L h (W 0) x) - (a : ℂ) * (g x * W h x) +
        (a : ℂ)^2 * ∫ s in Ioc 0 h, P s x by
    have H := integrate (D := fun x => g x * D x) (viscousCube_domain z r).1 he hT hp hi'
    exact ⟨H.1, joint.time hp, H.2⟩
  intro x hx
  have hx' : D x = (a : ℂ) * killedAt Q L h (G (lap f)) x - (a : ℂ) * W h x +
      (a : ℂ)^2 * ∫ s in Ioc 0 h, killedAt Q L s (Z (h-s)) x := (hc.1 x hx).2
  rw [hx', show W 0 = G (lap f) from hi]
  unfold P
  rw [integral_const_mul]
  ring

end

end SpontaneousStochasticity.PathResults.Pairing
