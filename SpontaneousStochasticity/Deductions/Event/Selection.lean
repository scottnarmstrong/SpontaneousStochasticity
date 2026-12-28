module

public import SpontaneousStochasticity.Deductions.InterfacesSelection
public import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Deductions.Assembly
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.SelectionGrid.Hull
import SpontaneousStochasticity.Event.Threshold
public import SpontaneousStochasticity.Deductions.Selection.Sample
import SpontaneousStochasticity.Markov.DualityCube
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Joint selection on the common exit grid -/

public section

namespace SpontaneousStochasticity.Deductions.Event

open Filter Homogenization MarkovProcess MeasureTheory Set PathResults Viscous
open Algsuperdiff.Frozen.Assumptions
open Interfaces.Event Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped ENNReal NNReal Topology Distributions

noncomputable section

/-- An exponential tail implies finiteness of the threshold almost surely. -/
theorem threshold_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S : Ω → ℝ≥0∞} {c C : ℝ} (hc : 0 < c)
    (htail : ∀ u : ℝ, 0 ≤ u → μ {j | ENNReal.ofReal u < S j} ≤
      ENNReal.ofReal (C * Real.exp (-c * u))) :
    ∀ᵐ j ∂μ, S j < ⊤ := by
  have hlim : Tendsto (fun u : ℝ => ENNReal.ofReal (C * Real.exp (-c * u))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun u : ℝ => Real.exp (-c * u)) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, id_eq, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] using
      ENNReal.tendsto_ofReal (hexp.const_mul C)
  have hz : μ {j | S j = ⊤} = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    refine (measure_mono ?_).trans (htail u hu)
    intro j hj
    change S j = ⊤ at hj
    change ENNReal.ofReal u < S j
    rw [hj]
    exact ENNReal.ofReal_lt_top
  rw [ae_iff]
  simpa only [not_lt_top_iff] using hz

/-- The selected path laws are jointly measurable by taking a dyadic weak limit. -/
theorem selected_measurable (hv : viscousLawsStmt) {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1/32) {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d γ)
    (L : A → Family d) (hL : selectedOnEvent hd hg hA L) :
    @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) := by
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  let e (j : A) : OmegaReg d γ := ⟨j.1, hA j.2⟩
  have he : Measurable e := measurable_subtype_coe.subtype_mk
  let ν (n : ℕ) : Ioi (0 : ℝ) := ⟨((1 : ℝ) / 2) ^ n, by change 0 < ((1 : ℝ) / 2) ^ n; positivity⟩
  have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    apply tendsto_comap_iff.mpr
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (ν n).2⟩
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact measurable_of_tendsto_metrizable
    (f := fun n (p : A × Vec d) => livePathLawFor hd hg (e p.1) (ν n) p.2)
    (fun n => ((hv.2 d hd γ hg (ν n)).1).comp
      ((he.comp measurable_fst).prodMk measurable_snd))
    (tendsto_pi_nhds.2 fun p => (hL p.1 p.2).comp hν)

/-- A strong Markov path family has the deterministic restart property. -/
theorem markov_of_strong {d : ℕ} {L : Family d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hK : IsStrongMarkovPathFamily L K) : markovFamily L :=
  ⟨hK.1, hK.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily hK⟩

/-- On a full restriction of the grid the closed-cube limits and compact tightness
give one family at every sample, with compact-uniform convergence and Feller kernels. -/
theorem select_on_grid (ht : gridTightStmt)
    {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32)
    {P : ProbabilityMeasure (ShellSequence d)} {c : ℝ} {k : ℕ → ℕ}
    (hc : c ∈ Ioc (0 : ℝ) 1) (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    {B : Set (ShellSequence d)} {A : ExitEvents d} (hgrid : selectionGrid hd hg P c k B A)
    {E : Set (ShellSequence d)} (hE : E ⊆ gridEvent B A k)
    (hEm : MeasurableSet E) (hEp : P.toMeasure E = 1) (hsgn : SignInvariant E)
    (hs : Selection.sampleSelectionUniformStmt) :
    ∃ (hreg : E ⊆ OmegaReg d γ) (L : E → Family d),
      selectedOnEvent hd hg hreg L ∧
      (∀ j : E, killedResolventsConverge hd hg ⟨j.1, hreg j.2⟩ ∧
        viscousTightFromCompacts hd hg ⟨j.1, hreg j.2⟩) ∧
      (∀ j : E, Continuous (L j)) ∧
      IsInviscidLimitFamily P (livePathLawFor hd hg) E hreg L ∧
      (∀ j : E, ∃ K : SubMarkovKernelSemigroup (Vec d),
        IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
      (∀ j : E, ∀ x, Tendsto (fun p : Ioi (0 : ℝ) × Vec d =>
        livePathLawFor hd hg ⟨j.1, hreg j.2⟩ p.1 p.2)
        (comap Subtype.val (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (L j x))) ∧
      (∀ j : E, ∀ x, (L j x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) := by
  let : NeZero d := ⟨by omega⟩
  have hreg : E ⊆ OmegaReg d γ := fun _ h => hgrid.1.2.2.1 (hE h).1
  let sample (j : E) : OmegaReg d γ := ⟨j.1, hreg j.2⟩
  have hbounds (j : E) := hgrid.2.2.2.2 (sample j) (hE j.2)
  have hprem (j : E) : killedResolventsConverge hd hg (sample j) ∧
      viscousTightFromCompacts hd hg (sample j) :=
    ⟨SelectionGrid.gridKilledResolventsConverge hd hg hgrid.1 (sample j) (hE j.2).1,
      ht d hd γ hg c k hc hk (sample j) (hbounds j) false⟩
  have hex (j : E) := hs d hd γ hg (sample j) (hprem j).1 (hprem j).2
  choose L K hfixed hmove hcont hmarkov hjoint hfeller huni hstarts using hex
  exact ⟨hreg, L, hfixed, hprem, hcont, ⟨hsgn, hEm, hEp, huni⟩,
    fun j => ⟨K j, hmarkov j, hfeller j (hbounds j false).2⟩, hjoint, hstarts⟩

/-- The compactly supported smooth killed occupation pairing of the two signs
is obtained by passing the positive-viscosity adjoint pairing to the limit. -/
theorem occupation_pairing (ho : Interfaces.Occupation.occupationModulusIStmt)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32)
    {P : ProbabilityMeasure (ShellSequence d)} {B E : Set (ShellSequence d)}
    (hB : Interfaces.Closed.isClosedCubeEvent hd hg P B) (hEB : E ⊆ B)
    (hreg : E ⊆ OmegaReg d γ) (hsgn : SignInvariant E)
    (L : E → Family d) (hL : selectedOnEvent hd hg hreg L)
    (j : E) (M n : ℕ+) (f g : 𝓓(triadicCube d M, ℝ)) :
    let j' : E := ⟨ShellField.negateSequence j.1, (hsgn j.1).2 j.2⟩
    let Q := triadicCube d M
    (∫ x in (Q : Set (Vec d)), g x * occupation (L j) Q n.val f x) =
      ∫ x in (Q : Set (Vec d)), f x * occupation (L j') Q n.val g x := by
  intro j' Q
  let r : ℝ := (3 : ℝ) ^ M.val
  let lam : Ioi (0 : ℝ) := ⟨n.val, by change 0 < (n.val : ℝ); exact_mod_cast n.pos⟩
  let F : C(Vec d, ℝ) := ⟨f, f.continuous⟩
  let G : C(Vec d, ℝ) := ⟨g, g.continuous⟩
  have hf (x : Vec d) (hx : x ∉ Q) : F x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (f.tsupport_subset h)
  have hg' (x : Vec d) (hx : x ∉ Q) : G x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (g.tsupport_subset h)
  have hcenter : (0 : Vec d) ∈ Q := by
    change (0 : Vec d) ∈ openCube 0 r
    simp [openCube, r]
  obtain ⟨u, hu, hu_unique⟩ := ho d hd γ hg P B E hreg L hL hB hEB j 0 M hcenter lam.1 lam.2 F hf
  obtain ⟨v, hv, hv_unique⟩ := ho d hd γ hg P B E hreg L hL hB hEB j' 0 M hcenter lam.1 lam.2 G hg'
  have hu_at (x : Vec d) (hx : x ∈ Q) : u x = occupation (L j) Q n.val f x := by
    obtain ⟨w, hw, huniq⟩ := ho d hd γ hg P B E hreg L hL hB hEB j x M hx lam.1 lam.2 F hf
    obtain ⟨_, a, ha, halim⟩ := hu.1
    obtain ⟨_, b, hb, hblim⟩ := hw.1
    have he := Markov.markov_cubeLimit_unique hd hg ⟨j.1, hreg j.2⟩ 0 (pow_pos zero_lt_three M.val)
      lam a b (ha.trans hb.symm) _ _ halim hblim
    exact (DFunLike.congr_fun he ⟨x, subset_closure hx⟩).trans hw.2
  have hv_at (x : Vec d) (hx : x ∈ Q) : v x = occupation (L j') Q n.val g x := by
    obtain ⟨w, hw, huniq⟩ := ho d hd γ hg P B E hreg L hL hB hEB j' x M hx lam.1 lam.2 G hg'
    obtain ⟨_, a, ha, halim⟩ := hv.1
    obtain ⟨_, b, hb, hblim⟩ := hw.1
    have he := Markov.markov_cubeLimit_unique hd hg ⟨j'.1, hreg j'.2⟩ 0 (pow_pos zero_lt_three M.val)
      lam a b (ha.trans hb.symm) _ _ halim hblim
    exact (DFunLike.congr_fun he ⟨x, subset_closure hx⟩).trans hw.2
  obtain ⟨_, a, ha, halim⟩ := hu.1
  obtain ⟨_, b, hb, hblim⟩ := hv.1
  have hp := Markov.markov_cubeLimit_pairing hd hg ⟨j.1, hreg j.2⟩ 0
    (pow_pos zero_lt_three M.val) lam a b _ _ halim hblim
  refine Eq.trans (integral_congr_ae ?_) (hp.trans (integral_congr_ae ?_))
  · filter_upwards [hb, ae_restrict_mem (μ := volume) Q.isOpen.measurableSet] with x hbx hx
    change x ∈ openCube 0 ((3 : ℝ) ^ M.val) at hx
    rw [hbx, extendCubeDatum_apply, dite_eq_left hx, Pairing.pairingClosedMapExtension,
      dite_eq_left (subset_closure hx)]
    change g x * occupation (L j) Q n.val f x = g x * u x
    rw [hu_at x hx]
  · filter_upwards [ha, ae_restrict_mem (μ := volume) Q.isOpen.measurableSet] with x hax hx
    change x ∈ openCube 0 ((3 : ℝ) ^ M.val) at hx
    rw [hax, extendCubeDatum_apply, dite_eq_left hx, Pairing.pairingClosedMapExtension,
      dite_eq_left (subset_closure hx)]
    change f x * v x = f x * occupation (L j') Q n.val g x
    rw [hv_at x hx]

end

end SpontaneousStochasticity.Deductions.Event
