module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.SkewConst

/-!
# Locality and representatives of the killed weak equation

The variational equation depends only on the restrictions of the coefficient and
solution to the domain. The pointwise representative carrier therefore cannot
serve as the equality type in a uniqueness theorem.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory

variable {d : ℕ} {Q : Set (Vec d)}

/-- The scalar weak equation uses the coefficient only almost everywhere on the domain. -/
theorem killedWeak_congr_coeff {a b : CoeffField d} (hab : a =ᵐ[volume.restrict Q] b)
    {f : Vec d → ℝ} {u : H1Function Q} :
    IsScalarForcedWeakSolution a Q f u ↔ IsScalarForcedWeakSolution b Q f u := by
  have h (v : H10Function Q) :
      (∫ x in Q, vecDot (matVecMul (a x) (u.grad x)) (v.toH1Function.grad x)) =
        ∫ x in Q, vecDot (matVecMul (b x) (u.grad x)) (v.toH1Function.grad x) := by
    apply integral_congr_ae
    filter_upwards [hab] with x hx
    rw [hx]
  exact ⟨fun ha => ⟨ha.1, fun v => (h v).symm.trans (ha.2 v)⟩,
    fun hb => ⟨hb.1, fun v => (h v).trans (hb.2 v)⟩⟩

/-- Adding a constant skew matrix preserves the scalar weak equation. -/
theorem killedWeak_add_skew_const {a : CoeffField d} {k : Mat d}
    (hk : matTranspose k = -k) {f : Vec d → ℝ} {u : H1Function Q} :
    IsScalarForcedWeakSolution (fun x => a x + k) Q f u ↔
      IsScalarForcedWeakSolution a Q f u := by
  have h : (fun x => a x + k - k) = a := funext fun x => add_sub_cancel_right (a x) k
  simpa only [h] using
    (Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.isScalarForcedWeakSolution_sub_skew_const
      (a := fun x => a x + k) hk (g := f) (u := u)).symm

private noncomputable def changeOutside (u : H10Function Q) (p : Vec d) :
    Vec d → ℝ := fun x => if x = p then u.toH1Function.toFun x + 1 else u.toH1Function.toFun x

private theorem changeOutside_eqOn (u : H10Function Q) {p : Vec d} (hp : p ∉ Q) :
    Set.EqOn (changeOutside u p) u.toH1Function.toFun Q := by
  intro x hx
  have hxp : x ≠ p := fun h => hp (h ▸ hx)
  simp only [changeOutside, ite_eq_right hxp]

private noncomputable def changeOutsideH10 (hQ : MeasurableSet Q) (u : H10Function Q)
    {p : Vec d} (hp : p ∉ Q) : H10Function Q := by
  have h := changeOutside_eqOn u hp
  have hae : changeOutside u p =ᵐ[volume.restrict Q] u.toH1Function.toFun :=
    (ae_restrict_mem hQ).mono fun _ hx => h hx
  refine { u with
    toH1Function := { u.toH1Function with
      toFun := changeOutside u p
      memL2 := (memLp_congr_ae hae).mpr u.toH1Function.memL2
      hasWeakGradient := ?_ }
    tendsto_approx := ?_ }
  · intro i φ hφ hc hs
    exact (setIntegral_congr_fun hQ (fun x hx => by rw [h hx])).trans
      (u.toH1Function.hasWeakGradient i φ hφ hc hs)
  · convert u.tendsto_approx using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [hae] with x hx
    exact congrArg (fun t => u.approx n x - t) hx

/-- On a proper measurable domain, the discounted scalar weak equation has no
unique solution under literal equality of the pointwise representatives. -/
theorem not_existsUnique_killedWeak_rep (hQ : MeasurableSet Q) {p : Vec d} (hp : p ∉ Q)
    (a : CoeffField d) (lam : ℝ) (f : Vec d → ℝ) :
    ¬ ∃! u : H10Function Q, IsScalarForcedWeakSolution a Q
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function := by
  rintro ⟨u, hu, huniq⟩
  let v := changeOutsideH10 hQ u hp
  have hval : Set.EqOn v.toH1Function.toFun u.toH1Function.toFun Q :=
    changeOutside_eqOn u hp
  have hforcer :
      (fun x => f x - lam * v.toH1Function.toFun x) =ᵐ[volume.restrict Q]
        (fun x => f x - lam * u.toH1Function.toFun x) :=
    (ae_restrict_mem hQ).mono fun x hx => congrArg (fun t => f x - lam * t) (hval hx)
  have hv : IsScalarForcedWeakSolution a Q
      (fun x => f x - lam * v.toH1Function.toFun x) v.toH1Function := by
    refine ⟨(memLp_congr_ae hforcer).mpr hu.1, fun w => ?_⟩
    exact (hu.2 w).trans (integral_congr_ae (hforcer.symm.mono fun x hx => congrArg (fun t => t * w.toH1Function.toFun x) hx))
  have hpoint := congrArg (fun w : H10Function Q => w.toH1Function.toFun p) (huniq v hv)
  change changeOutside u p p = u.toH1Function.toFun p at hpoint
  rw [changeOutside, ite_eq_left rfl, add_eq_left] at hpoint
  exact one_ne_zero hpoint

/-- The obstruction applies to the actual anchored coefficient on every
positive-dimensional cube. -/
theorem not_existsUnique_killedWeak_anchored [NeZero d] {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r nu lam : ℝ) (f : Vec d → ℝ) :
    ¬ ∃! u : H10Function (openCube z r), IsScalarForcedWeakSolution
      (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x) (openCube z r)
      (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function := by
  have hQ : MeasurableSet (openCube z r) :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ioo)
  let p : Vec d := fun i => z i + r / 2
  have hp : p ∉ openCube z r := by
    intro h
    exact lt_irrefl _ ((Set.mem_pi.mp h (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ : Fin d)
      (Set.mem_univ _)).2)
  exact not_existsUnique_killedWeak_rep hQ hp _ _ _

end SpontaneousStochasticity.Resolvent
