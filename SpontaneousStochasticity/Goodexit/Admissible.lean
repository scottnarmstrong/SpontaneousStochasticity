module

public import SpontaneousStochasticity.Statements.Defs.IsStrongMarkovPathFamily
public import SpontaneousStochasticity.Resolvent.Killed.Representative
public import SpontaneousStochasticity.Gauge.Cutoff
public import MarkovProcess.Lifetime.ExitTime
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Admissible cube-exit laws

Admissibility refers to the canonical continuous Dirichlet representative of
the zero-discount unit-load resolvent. Negating the sample implements the
negative sign in the anchored stream.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess MeasureTheory Resolvent
open DivergenceFormProcess.Form
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ} {nu : ℝ}

/-- The continuous representative of the torsion solution in a cube for the
anchored stream of the supplied sample. -/
@[expose] noncomputable def cubeExitTorsion (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hnu : 0 < nu) (z : Vec d) (n : ℤ) :
    C(closure (openCube z ((3 : ℝ) ^ n)), ℝ) :=
  letI := (killed_openCube_domain z ((3 : ℝ) ^ n)).isFiniteMeasure_restrict_volume
  killedResolventRep hd hgamma j z (zpow_pos (by norm_num) n) hnu le_rfl
    (Lp.const 2 (volume.restrict (openCube z ((3 : ℝ) ^ n))) 1)
    ((memLp_top_const (1 : ℝ)).ae_eq (Lp.coeFn_const 2 (volume.restrict (openCube z ((3 : ℝ) ^ n))) (1 : ℝ)).symm)

/-- The torsion representative is continuous up to the boundary, vanishes
there, and represents the zero-trace weak solution with scalar load one. -/
theorem cubeExitTorsion_spec (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hnu : 0 < nu) (z : Vec d) (n : ℤ) :
    let Q := openCube z ((3 : ℝ) ^ n)
    let w := cubeExitTorsion hd hgamma j hnu z n
    (∀ x : closure Q, (x : Vec d) ∉ Q → w x = 0) ∧
      ∃ u : H10Function Q,
        IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x)
          Q (fun _ => 1) u.toH1Function ∧
        ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q, u.toH1Function.toFun x = w ⟨x, hx⟩ := by
  intro Q w
  let r := (3 : ℝ) ^ n
  let := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  let f : ScalarL2 Q := Lp.const 2 (volume.restrict Q) 1
  have hfOne : ⇑f =ᵐ[volume.restrict Q] fun _ => 1 :=
    Lp.coeFn_const 2 (volume.restrict Q) (1 : ℝ)
  have hf : MemLp f ∞ (volume.restrict Q) :=
    (memLp_top_const (1 : ℝ)).ae_eq hfOne.symm
  have hrep := (killedResolventRep_spec hd hgamma j z (zpow_pos (by norm_num) n)
    hnu le_rfl f hf w).2 rfl
  obtain ⟨u, huclass, hu⟩ := killedResolvent_exists_weak_lift hgamma j z r hnu le_rfl f
  have hload : (fun x => f x - (0 : ℝ) * u.toH1Function.toFun x) =ᵐ[volume.restrict Q]
      fun _ => 1 := by
    simpa only [zero_mul, sub_zero] using hfOne
  refine ⟨hrep.1, u, ⟨hu.1.ae_eq hload, fun v => (hu.2 v).trans ?_⟩, ?_⟩
  · exact integral_congr_ae (hload.mono fun x hx => congrArg (· * v.toH1Function.toFun x) hx)
  · have h := hrep.2
    rw [← huclass, ZeroTraceSobolev.toL2_ofH10Function] at h
    filter_upwards [u.toH1Function.coeFn_toScalarL2, h] with x hx hxrep hQ
    exact hx.symm.trans (hxrep hQ)

/-- An admissible family at a fixed viscosity and signed sample is strong
Markov and has the prescribed finite mean exit time from every translated
triadic cube and every start in it. -/
@[expose] def IsAdmissibleExitFamily (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (hnu : 0 < nu) (negative : Bool) (L : Vec d → PathLaw d)
    (K : SubMarkovKernelSemigroup (Vec d)) : Prop :=
  IsStrongMarkovPathFamily L K ∧
    ∀ (z : Vec d) (n : ℤ) (x : Vec d) (hx : x ∈ openCube z ((3 : ℝ) ^ n)),
      let j' := if negative then Gauge.negateOmegaReg j else j
      let mean := ∫⁻ w, ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ n)) w ∂(L x).toMeasure
      mean < ⊤ ∧ mean.toReal = cubeExitTorsion hd hgamma j' hnu z n ⟨x, subset_closure hx⟩

end SpontaneousStochasticity.Goodexit
