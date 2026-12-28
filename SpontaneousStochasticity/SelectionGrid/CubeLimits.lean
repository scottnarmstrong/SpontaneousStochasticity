module

public import SpontaneousStochasticity.Interfaces.Gridselect
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Algebra.Indicator

/-! # Closed-cube limits as ambient continuous zero extensions -/

public section

namespace SpontaneousStochasticity.SelectionGrid

open Algsuperdiff.Frozen.Assumptions Filter Homogenization Interfaces.Gridselect
open MeasureTheory Resolvent Set Topology
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open scoped BoundedContinuousFunction ENNReal ZeroAtInfty

private theorem gridC0_extendContinuous {X : Type*} [MetricSpace X] {Q : Set X}
    (hQ : IsOpen Q) (f : C₀(Q, ℝ)) :
    ∃ g : C(X, ℝ), ∀ x : Q, g x.1 = f x := by
  classical
  let g (x : X) := if hx : x ∈ Q then f ⟨x, hx⟩ else 0
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ Q
    · have hcont : ContinuousOn g Q := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        refine f.continuous.congr fun y => ?_
        change f y = (if hy : y.1 ∈ Q then f ⟨y.1, hy⟩ else 0)
        rw [dite_eq_left y.2]
      exact hcont.continuousAt (hQ.mem_nhds hx)
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨K, hK, hsmall⟩ := mem_cocompact.mp
        ((Metric.tendsto_nhds.mp f.zero_at_infty') ε hε)
      have hopen : IsOpen ((Subtype.val '' K : Set X)ᶜ) :=
        (hK.image continuous_subtype_val).isClosed.isOpen_compl
      have hxK : x ∈ (Subtype.val '' K : Set X)ᶜ := by
        rintro ⟨y, _, rfl⟩
        exact hx y.2
      filter_upwards [hopen.mem_nhds hxK] with y hy
      by_cases hyQ : y ∈ Q
      · rw [show g y = f ⟨y, hyQ⟩ from dite_eq_left hyQ, show g x = 0 from dite_eq_right hx]
        exact hsmall (show (⟨y, hyQ⟩ : Q) ∈ Kᶜ from fun h => hy ⟨_, h, rfl⟩)
      · simpa only [g, dite_eq_right hyQ, dite_eq_right hx, dist_self] using hε
  exact ⟨⟨g, hg⟩, fun x => dite_eq_left x.2⟩

private theorem gridAmbientLimit {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {cc : Set (ShellSequence d)} (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P cc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ cc)
    (M : ℤ) (z : Vec d) (hz : z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (M - 2)))
    {r : ℝ} (hr : r = (3 : ℝ) ^ M) (hrpos : 0 < r)
    (lam : Set.Ioi (0 : ℝ)) (f : openCube z r →ᵇ ℝ)
    (g : C(closure (openCube z r), ℝ))
    (hfg : ∀ x : openCube z r, g ⟨x.1, subset_closure x.2⟩ = f x) :
    ∃! v, isZeroKilledResolvent hd hg j z hrpos lam f v := by
  subst r
  classical
  choose n hn using hz
  have hz' : z = fun i => (3 : ℝ) ^ (M - 2) * (n i : ℝ) := funext hn
  subst z
  let z : Vec d := fun i => (3 : ℝ) ^ (M - 2) * (n i : ℝ)
  let r : ℝ := (3 : ℝ) ^ M
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  have htop : MemLp (Viscous.extendCubeDatum Q f) ∞ (volume.restrict Q) :=
    memLp_top_of_bound (Viscous.measurable_extendCubeDatum z r f).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using Viscous.abs_extendCubeDatum_le_norm z r f x)
  have htwo := htop.mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
  let load : KilledBoundedLoad Q :=
    ⟨htwo.toLp _, htop.ae_eq htwo.coeFn_toLp.symm⟩
  have hae : (load.1 : Vec d → ℝ) =ᵐ[volume.restrict Q] Viscous.extendCubeDatum Q f :=
    htwo.coeFn_toLp
  have hload : (load.1 : Vec d → ℝ) =ᵐ[volume.restrict Q] Pairing.pairingClosedMapExtension g := by
    refine hae.trans ((ae_restrict_iff' hQ.isOpen.measurableSet).mpr (Eventually.of_forall fun x hx => ?_))
    rw [Viscous.extendCubeDatum_apply, dite_eq_left hx, Pairing.pairingClosedMapExtension, dite_eq_left (subset_closure hx)]
    exact (hfg ⟨x, hx⟩).symm
  obtain ⟨u, hu, hu_unique⟩ := hcc.2.2.2 j hj M n 0 lam Fin.elim0 load Fin.elim0
    ⟨g, hload⟩ (fun i => Fin.elim0 i) false
  obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq (s := closure Q) isClosed_closure u
  have hv_apply (x : closure Q) : v x.1 = u x := DFunLike.congr_fun hv x
  let w := Q.indicator (v : Vec d → ℝ)
  have hwc : Continuous w := by
    refine continuous_indicator ?_ v.continuous.continuousOn
    intro x hx
    rw [frontier, hQ.isOpen.interior_eq] at hx
    exact (hv_apply ⟨x, hx.1⟩).trans (hu.2 ⟨x, hx.1⟩ hx.2)
  have hw0 (x : Vec d) (hx : x ∉ Q) : w x = 0 := indicator_of_notMem hx _
  have hwu : (⟨fun x : closure Q => w x.1, hwc.comp continuous_subtype_val⟩ :
      C(closure Q, ℝ)) = u := by
    ext x
    by_cases hx : x.1 ∈ Q
    · exact (indicator_of_mem hx _).trans (hv_apply x)
    · exact (hw0 x.1 hx).trans (hu.2 x hx).symm
  refine ⟨⟨w, hwc⟩, ⟨hw0, load, hae, ?_⟩, ?_⟩
  · change Interfaces.Closed.isClosedCubeIterateLimit hd hg j false z hrpos lam load []
      ⟨fun x => w x.1, hwc.comp continuous_subtype_val⟩
    rw [hwu]
    simpa only [List.ofFn_zero] using hu
  · intro w' hw'
    obtain ⟨hw'0, load', hae', hw'lim⟩ := hw'
    have hloads : load' = load :=
      Subtype.ext (Lp.ext (hae'.trans hae.symm))
    subst load'
    have heq := hu_unique _ (by simpa only [List.ofFn_zero] using hw'lim)
    apply ContinuousMap.ext
    intro x
    by_cases hx : x ∈ Q
    · let y : closure Q := ⟨x, subset_closure hx⟩
      exact (DFunLike.congr_fun heq y).trans (DFunLike.congr_fun hwu y).symm
    · exact (hw'0 x hx).trans (hw0 x hx).symm

/-- Closed-cube convergence determines the ambient zero extension for continuous closed-cube loads. -/
theorem zeroKilledResolventExistsUnique : zeroKilledResolventExistsUniqueStmt := by
  intro d hd gamma hg P cc hcc j hj M z hz lam r Q g
  let : NeZero d := ⟨by omega⟩
  exact gridAmbientLimit hd hg hcc j hj M z hz rfl (zpow_pos zero_lt_three M) lam _ g (fun _ => rfl)

/-- The closed-cube event supplies the centered killed-resolvent convergence used for selection. -/
theorem gridKilledResolventsConverge {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {cc : Set (ShellSequence d)} :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
    Interfaces.Closed.isClosedCubeEvent hd hg P cc →
      ∀ j : OmegaReg d gamma, j.1 ∈ cc → killedResolventsConverge hd hg j := by
  intro hcc j hj M lam f
  let : NeZero d := ⟨by omega⟩
  let Q : Set (Vec d) := triadicCube d M
  obtain ⟨g, hg'⟩ := gridC0_extendContinuous (Q := Q) (triadicCube d M).isOpen f
  let M' : ℤ := M.val
  have hz : (0 : Vec d) ∈ triadicLattice (d := d) ((3 : ℝ) ^ (M' - 2)) := by
    intro i
    exact ⟨0, by simp⟩
  have hr : (3 : ℝ) ^ M' = (3 : ℝ) ^ M.val := zpow_natCast _ _
  let g' : C(closure Q, ℝ) := ⟨fun x => g x.1, g.continuous.comp continuous_subtype_val⟩
  obtain ⟨w, hw, _⟩ := gridAmbientLimit hd hg hcc j hj M' 0 hz hr.symm
    (pow_pos zero_lt_three M.val) lam f.toBCF g' hg'
  exact ⟨w, hw⟩

end SpontaneousStochasticity.SelectionGrid
