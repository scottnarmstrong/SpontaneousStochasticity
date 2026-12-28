module

public import SpontaneousStochasticity.Goodexit.Admissible
public import SpontaneousStochasticity.Statements.Defs.IsViscousPathFamily
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary

/-! # Admissibility of the viscous path laws for cube-exit estimates -/

public section

namespace SpontaneousStochasticity.Threshold

open Homogenization MarkovProcess MeasureTheory Resolvent Viscous
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal BoundedContinuousFunction

variable {d : ℕ} [NeZero d] {gamma : ℝ}

/-- The zero-discount, unit-load identity makes either signed viscous family
admissible, with finite mean exit time from every interior start. -/
theorem viscous_admissible_exit_family (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (negative : Bool) (L : Vec d → PathLaw d)
    (hL : IsViscousPathFamily hg (if negative then Gauge.negateOmegaReg j else j) nu L) :
    ∃ K : SubMarkovKernelSemigroup (Vec d),
      Goodexit.IsAdmissibleExitFamily hd hg j nu.2 negative L K := by
  let js := if negative then Gauge.negateOmegaReg j else j
  obtain ⟨K, hK⟩ := hL.1
  refine ⟨K, hK, ?_⟩
  intro z n x hx
  let r := (3 : ℝ) ^ n
  let Q := openCube z r
  let f : Q →ᵇ ℝ := BoundedContinuousFunction.const Q 1
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hQ := killed_openCube_domain z r
  have hfin := viscous_mean_exit_finite hL z hr hx
  refine ⟨hfin, ?_⟩
  have hm := ContinuousPath.measurable_exitTime Q hQ.isOpen
  rw [← integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)]
  have he := viscous_mean_exit_eq_cubeRep hd hL z hr hx
  dsimp only at he
  rw [← he]
  let F := extendCubeDatum Q f
  let hF := measurable_extendCubeDatum z r f
  let hbound := abs_extendCubeDatum_le_norm z r f
  let v := viscousCubeRep hg js nu hd z hr 0 le_rfl F hF hbound
  obtain ⟨hv0, u, huv, hu⟩ := viscousCubeRep_spec hg js nu hd z hr 0 le_rfl F hF hbound
  let vc : C(closure Q, ℝ) := ⟨fun y => v y, v.continuous.comp continuous_subtype_val⟩
  let := hQ.isFiniteMeasure_restrict_volume
  let load : ScalarL2 Q := Lp.const 2 (volume.restrict Q) 1
  have hload : ⇑load =ᵐ[volume.restrict Q] fun _ => 1 :=
    Lp.coeFn_const 2 (volume.restrict Q) (1 : ℝ)
  have hloadTop : MemLp load ∞ (volume.restrict Q) :=
    (memLp_top_const (1 : ℝ)).ae_eq hload.symm
  have hsource : (fun y => F y - (0 : ℝ) * u.toH1Function.toFun y) =ᵐ[volume.restrict Q]
      fun y => load y - (0 : ℝ) * u.toH1Function.toFun y := by
    filter_upwards [hload, ae_restrict_mem hQ.isOpen.measurableSet] with y hy hyQ
    classical
    simp [F, f, extendCubeDatum, hy, hyQ]
  have hu' : IsScalarForcedWeakSolution (viscousAnalyticData hg js nu hd).a Q
      (fun y => load y - (0 : ℝ) * u.toH1Function.toFun y) u.toH1Function :=
    ⟨hu.1.ae_eq hsource, fun w => (hu.2 w).trans
      (integral_congr_ae (hsource.mono fun y hy => congrArg (· * w.toFun y) hy))⟩
  have hclass := killedResolvent_eq_of_weak_lift hg js z r nu.2 le_rfl load u hu'
  have hv : vc = killedResolventRep hd hg js z hr nu.2 le_rfl load hloadTop := by
    apply (killedResolventRep_spec hd hg js z hr nu.2 le_rfl load hloadTop vc).1
    refine ⟨fun y hy => hv0 y hy, ?_⟩
    rw [← hclass, toL2_ofH10Function]
    filter_upwards [u.toH1Function.coeFn_toScalarL2, huv] with y hy hyv hyQ
    exact hy.trans hyv
  exact congrArg (fun w : C(closure Q, ℝ) => w ⟨x, subset_closure hx⟩) hv

end SpontaneousStochasticity.Threshold
