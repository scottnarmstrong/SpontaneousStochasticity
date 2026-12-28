module

public import SpontaneousStochasticity.Deductions.Graph.Semigroup
public import SpontaneousStochasticity.Deductions.Graph.Events
public import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.Killedgraph.Kernel
import SpontaneousStochasticity.Killedgraph.Laplace
import SpontaneousStochasticity.Killedgraph.Occupation
import SpontaneousStochasticity.Killedgraph.Density
import SpontaneousStochasticity.Killedgraph.Generator
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Twoform.Adjoint

/-! # Identification of the killed generator by its Laplace resolvent -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Algsuperdiff.Frozen.Assumptions Yaglom MarkovProcess CurrentResults Filter Homogenization Killedgraph MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Interfaces.Closed Interfaces.Event Interfaces.Invariance Interfaces.Killedgraph Interfaces.Occupation
open scoped BoundedContinuousFunction NNReal ENNReal RealInnerProductSpace

variable {d : ℕ}

private theorem occupation_existsUnique_zeroKilled {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {Acc : Set (ShellSequence d)} (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P Acc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ Acc) (M : ℕ+) (lam : Ioi (0 : ℝ)) (f : C(Vec d, ℝ)) :
    ∃! u, Interfaces.Gridselect.isZeroKilledResolvent hd hg j 0
      (pow_pos zero_lt_three M.val) lam
      (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u := by
  let m : ℤ := M.val
  have hz : (0 : Vec d) ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) := by
    intro i
    exact ⟨0, by simp⟩
  let s : ℝ := (3 : ℝ) ^ m
  have hs : s = (3 : ℝ) ^ M.val := zpow_natCast _ _
  let f' := f.restrict (closure (openCube (0 : Vec d) s))
  let a : Ioi (0 : ℝ) := ⟨s, zpow_pos zero_lt_three m⟩
  let b : Ioi (0 : ℝ) := ⟨(3 : ℝ) ^ M.val, pow_pos zero_lt_three M.val⟩
  let S (r : Ioi (0 : ℝ)) := ∃! u,
    Interfaces.Gridselect.isZeroKilledResolvent hd hg j 0 r.2 lam
      (Viscous.restrictCubeContinuous 0 r.1 f) u
  have ha : S a := SelectionGrid.zeroKilledResolventExistsUnique hd hg P Acc hcc j hj m 0 hz lam f'
  have hab : a = b := Subtype.ext hs
  have hb : S b := (congrArg S hab).mp ha
  exact hb

/-- On compact continuous tests, the killed occupation gives the Laplace
resolvent of the strongly continuous contraction semigroup. Density extends
the identity to the full generator graph. -/
theorem killed_resolvent_at_sample [NeZero d] (hocc : occupationModulusIStmt)
    (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    {Acc A : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc)
    (hsub : A ⊆ Acc) (hA : A ⊆ OmegaReg d γ)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (j : A) (hInv : hasDissipationLebesgueInvariance (L j))
    (M : ℕ+) (shift : PosReal)
    (S : ℝ≥0 → ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ]
      ScalarL2 (triadicCube d M : Set (Vec d)))
    (hS : isKilledL2Semigroup (L j) (triadicCube d M) S) :
    ∃ R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d)),
      isStrongKilledResolventLimit hg ⟨j.1, hA j.2⟩ 0 ((3 : ℝ) ^ M.val) shift R ∧
      ∀ f u, isKilledGraphResolvent (L j) (triadicCube d M) shift.1 f u ↔ u = R f := by
  let Q := triadicCube d M
  let H := ScalarL2 (Q : Set (Vec d))
  let μ : Measure (Vec d) := volume.restrict (Q : Set (Vec d))
  let : IsFiniteMeasure μ :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isFiniteMeasure_restrict_volume
  let sample : OmegaReg d γ := ⟨j.1, hA j.2⟩
  have hsample : sample.1 ∈ Acc := hsub j.2
  obtain ⟨R, _, hR, hrep⟩ := killedgraph_dirichlet_limit hd hg hAcc sample hsample M shift
  have hL := measurable_killedgraph_selectedLaw hd hg (hsel j)
  let T := killedgraphSemigroupBundle hS
  have hIdentify : T.resolvent shift = R := by
    have hClosed : IsClosed {g : H | T.resolvent shift g = R g} :=
      isClosed_eq (T.resolvent shift).continuous R.continuous
    have hSub : {g : H | ∃ f : C(Vec d, ℝ),
        HasCompactSupport f ∧ tsupport (⇑f) ⊆ (Q : Set (Vec d)) ∧ g =ᵐ[μ] f} ⊆
        {g : H | T.resolvent shift g = R g} := by
      rintro g ⟨f, hf, hSupp, hgf⟩
      obtain ⟨u, hu, huniq⟩ := occupation_existsUnique_zeroKilled hd hg hAcc sample hsample M shift f
      let F : Vec d →ᵇ ℝ :=
        (⟨f, hf⟩ : CompactlySupportedContinuousMap (Vec d) ℝ).toBoundedContinuousFunction
      have hf0 : ∀ y ∉ (Q : Set (Vec d)), f y = 0 := fun y hy =>
        image_eq_zero_of_notMem_tsupport (fun h => hy (hSupp h))
      have hPoint (x : Vec d) (hx : x ∈ (Q : Set (Vec d))) :
          u x = ∫ t in Ici (0 : ℝ), Real.exp (-shift.1 * t) *
            (∫ w in {w : ContinuousPath (Vec d) |
              ENNReal.ofReal t < ContinuousPath.exitTime (Q : Set (Vec d)) w},
              f (w t.toNNReal) ∂(L j x).toMeasure) := by
        obtain ⟨z, hz, _⟩ := hocc d hd γ hg P Acc A hA L hsel hAcc hsub j x M hx
          shift.1 shift.2 f hf0
        have hzu : z = u := huniq z hz.1
        rw [← hzu, hz.2]
        exact killedgraph_integral_occupation_eq_laplace Q shift.2 (L j x)
          f.continuous.measurable (b := ‖F‖) fun y => F.norm_coe_le_norm y
      change T.resolvent shift g = R g
      apply ext_inner_left ℝ
      intro v
      rw [killedgraph_laplace_pairing (L j) hL hInv Q T
        (fun a => (hS.2.2.2 a).2) shift F g v hgf.symm, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hrep f u hSupp hu g hgf, ae_restrict_mem Q.isOpen.measurableSet]
        with x hx hxQ
      rw [Real.inner_apply, hx, hPoint x hxQ]
      rfl
    ext g : 1
    exact closure_minimal hSub hClosed (killedgraph_dense_compact_tests Q g)
  refine ⟨R, hR, fun f u => ?_⟩
  have h := killedgraph_resolvent_iff T (fun a => (hS.2.2.2 a).2) shift f u
  rw [hIdentify] at h
  exact h

private theorem adjoint_graph_of_resolvent
    {L Lr : Vec d → PathLaw d} {Q : Opens (Vec d)}
    {R : ScalarL2 (Q : Set (Vec d)) →L[ℝ] ScalarL2 (Q : Set (Vec d))}
    (hR : ∀ f u, isKilledGraphResolvent L Q 1 f u ↔ u = R f)
    (hS : ∀ f u, isKilledGraphResolvent Lr Q 1 f u ↔ u = R.adjoint f)
    (z y : ScalarL2 (Q : Set (Vec d))) :
    HasPathGeneratorValue Lr Q z y ↔ AdjointValue L Q z y := by
  simp only [isKilledGraphResolvent, one_smul] at hR hS
  have he := hS (z - y) z
  rw [sub_sub_cancel] at he
  rw [he]
  constructor
  · intro hz x v hx
    have hu := hR (x - v) x
    rw [sub_sub_cancel] at hu
    have h := congrArg (fun a => inner ℝ a (x - v)) hz
    rw [ContinuousLinearMap.adjoint_inner_left, ← hu.mp hx, inner_sub_right, inner_sub_left] at h
    linarith only [h]
  · intro hz
    apply ext_inner_right ℝ
    intro f
    have h := hz (R f) (R f - f) ((hR f (R f)).mpr rfl)
    rw [inner_sub_right] at h
    rw [ContinuousLinearMap.adjoint_inner_left, inner_sub_left, ← h, sub_sub_cancel]

/-- The two semigroups and the two Laplace resolvents on a signed sample. -/
theorem signed_killed_at_sample [NeZero d] (hocc : occupationModulusIStmt)
    (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    {Acc A : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc)
    (hsub : A ⊆ Acc) (hA : A ⊆ OmegaReg d γ)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (s sr : A) (hneg : sr.1 = ShellField.negateSequence s.1)
    (hinv : ∀ j : A, hasDissipationLebesgueInvariance (L j)) (M : ℕ+)
    (hMarkov : ∀ j : A, ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (L j) K) :
    let k : OmegaReg d γ := ⟨s.1, hA s.2⟩
    let Q := triadicCube d M
    let H := ScalarL2 (Q : Set (Vec d))
    (∃! S, isKilledL2Semigroup (L s) Q S) ∧ (∃! T, isKilledL2Semigroup (L sr) Q T) ∧
    (∀ lam : PosReal, ∃ R : H →L[ℝ] H,
      isStrongKilledResolventLimit hg k 0 ((3 : ℝ) ^ M.val) lam R ∧
      isStrongKilledResolventLimit hg (Gauge.negateOmegaReg k) 0 ((3 : ℝ) ^ M.val) lam R.adjoint ∧
      (∀ f u, isKilledGraphResolvent (L s) Q lam.1 f u ↔ u = R f) ∧
      (∀ f u, isKilledGraphResolvent (L sr) Q lam.1 f u ↔ u = R.adjoint f)) ∧
    ∀ z y, HasPathGeneratorValue (L sr) Q z y ↔ AdjointValue (L s) Q z y := by
  intro k Q H
  have hS := killed_semigroup_at_sample hd hg hA L hsel s (hinv s) M (hMarkov s)
  have hSr := killed_semigroup_at_sample hd hg hA L hsel sr (hinv sr) M (hMarkov sr)
  let S := hS.exists.choose
  have hSS := hS.exists.choose_spec
  let T := hSr.exists.choose
  have hTT := hSr.exists.choose_spec
  have pair (lam : PosReal) : ∃ R : H →L[ℝ] H,
      isStrongKilledResolventLimit hg k 0 ((3 : ℝ) ^ M.val) lam R ∧
      isStrongKilledResolventLimit hg (Gauge.negateOmegaReg k) 0 ((3 : ℝ) ^ M.val) lam R.adjoint ∧
      (∀ f u, isKilledGraphResolvent (L s) Q lam.1 f u ↔ u = R f) ∧
      (∀ f u, isKilledGraphResolvent (L sr) Q lam.1 f u ↔ u = R.adjoint f) := by
    obtain ⟨R, hR, hr⟩ := killed_resolvent_at_sample hocc hd hg P hAcc hsub hA L hsel s
      (hinv s) M lam S hSS
    obtain ⟨U, hU, hu⟩ := killed_resolvent_at_sample hocc hd hg P hAcc hsub hA L hsel sr
      (hinv sr) M lam T hTT
    have hk : (⟨sr.1, hA sr.2⟩ : OmegaReg d γ) = Gauge.negateOmegaReg k := Subtype.ext hneg
    rw [hk] at hU
    have he := Twoform.twoform_adjoint_of_strong_limits hg k 0 ((3 : ℝ) ^ M.val) lam R U hR hU
    rw [← he] at hU hu
    exact ⟨R, hR, hU, hr, hu⟩
  refine ⟨hS, hSr, pair, ?_⟩
  obtain ⟨R, _, _, hR, hT⟩ := pair ⟨1, one_pos⟩
  exact adjoint_graph_of_resolvent (R := R) hR hT

/-- The Markov clause of Proposition 2.7 on a common signed probability-one
event for the canonical inviscid limits. -/
def selectionMarkovOnEventStmt : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (c : ℝ), 0 < c →
    ∃ g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32},
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ c P →
      let hg : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      ∃ (A : Set (ShellSequence d)) (hA : A ⊆ OmegaReg d γ) (L : A → Vec d → PathLaw d),
        IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hA L ∧
        ∀ j : A, ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (L j) K

/-- Lemma 10.3. The killed contraction semigroups for opposite signs
have mutually adjoint generator graphs. -/
theorem killedSemigroup (hI : dissInvarianceIiStmt) (hocc : occupationModulusIStmt)
    (hl : latticeStmt) (hi : iteratesStmt) (hSelection : selectionMarkovOnEventStmt) :
    killedSemigroupStmt := by
  intro d _ hd c hc
  obtain ⟨gAcc, hEvent⟩ := closed_event hl hi d hd c hc
  obtain ⟨gMarkov, hMarkovEvent⟩ := hSelection d hd c hc
  let g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32} :=
    ⟨min gAcc.1 gMarkov.1, lt_min gAcc.2.1 gMarkov.2.1,
      (min_le_left ..).trans gAcc.2.2⟩
  refine ⟨g, ?_⟩
  intro γ hγ P hP hg A hA L hL
  obtain ⟨Acc, hAcc⟩ := hEvent γ ⟨hγ.1, hγ.2.trans (min_le_left ..)⟩ P hP
  obtain ⟨E, hE, LMarkov, hLimitMarkov, hMarkov⟩ :=
    hMarkovEvent γ ⟨hγ.1, hγ.2.trans (min_le_right ..)⟩ P hP
  obtain ⟨hsA, hmA, hpA⟩ := signed_intersection hP hL.1 hL.2.1 hL.2.2.1
    hAcc.1 hAcc.2.1
  obtain ⟨hs, hm, hp⟩ := signed_intersection hP hsA hmA hpA hLimitMarkov.2.1 hLimitMarkov.2.2.1
  let B := (A ∩ (Acc ∩ ShellField.negateSequence ⁻¹' Acc)) ∩
    (E ∩ ShellField.negateSequence ⁻¹' E)
  have hBA : B ⊆ A := inter_subset_left.trans inter_subset_left
  refine ⟨B, hBA, hs, hm, hp, ?_⟩
  intro j hj M
  let s : B := ⟨j.1, hj⟩
  let sr : B := ⟨ShellField.negateSequence j.1, (hs j.1).2 hj⟩
  let hreg : B ⊆ OmegaReg d γ := hBA.trans hA
  let F : B → Vec d → PathLaw d := fun p => L ⟨p.1, hBA p.2⟩
  have hV := Viscous.livePathLawFor_isViscousPathFamily hd hg
  have hsel : selectedOnEvent hd hg hreg F := fun p =>
    LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg hV hL ⟨p.1, hBA p.2⟩
  have hinv (p : B) : hasDissipationLebesgueInvariance (F p) :=
    (hI.1 d hd γ hg).2 P A hA L hL ⟨p.1, hBA p.2⟩
  have hsub : B ⊆ Acc := fun _ h => h.1.2.1
  have hFMarkov (p : B) : ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily (F p) K := by
    let q : E := ⟨p.1, p.2.2.1⟩
    have hq := LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg hV hLimitMarkov q
    have heq : F p = LMarkov q :=
      LimitSelection.isInviscidLimitFamily_eq_selectedPathLaw hd hg hV hL ⟨p.1, hBA p.2⟩ hq
    rw [heq]
    exact hMarkov q
  exact signed_killed_at_sample hocc hd hg P hAcc hsub hreg F hsel s sr rfl hinv M hFMarkov

end SpontaneousStochasticity.Deductions.Graph
