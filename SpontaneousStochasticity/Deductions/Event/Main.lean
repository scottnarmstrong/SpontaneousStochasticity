module

public import SpontaneousStochasticity.Deductions.Event.Thresholds
public import SpontaneousStochasticity.Interfaces.Selectroot
import SpontaneousStochasticity.Deductions.Assembly
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.SelectionGrid.Hull

/-! # The common selection and exit event and the quenched path law -/

public section

namespace SpontaneousStochasticity.Deductions.Event

open Filter Homogenization MarkovProcess MeasureTheory Set PathResults Viscous
open Algsuperdiff.Frozen.Assumptions
open Interfaces.Event Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov
open scoped ENNReal NNReal Topology

/-- Proposition 2.7. Selection, Feller regularity, duality and joint measurability
hold on one sign and dilation invariant full event with logarithmic exit thresholds. -/
theorem selectionProp (hv : viscousLawsStmt) (hg : exitGridStmt) (ht : gridTightStmt)
    (ho : Interfaces.Occupation.occupationModulusIStmt)
    (hd : dualityStmt) (hs : Selection.sampleSelectionUniformStmt) : selectionPropStmt := by
  refine ⟨conditionalSelection (Selection.sampleSelection_of_uniform hs), ?_⟩
  intro d hdim cstar hcstar c C hc _
  obtain ⟨g, hgrid⟩ := hg d hdim cstar hcstar
  refine ⟨3 / c, ⟨g.1, g.2⟩, by positivity, ?_⟩
  intro γ hγ P hP δ Creg C₀ ep S hS htail hsmall
  obtain ⟨cg, k, hcg, hk, hG⟩ := hgrid γ hγ
  obtain ⟨B, A, hBA⟩ := hG P hP
  obtain ⟨hlog, hlogfull⟩ := SpontaneousStochasticity.Event.event_threshold_log_bound P S c C hc hS htail
  let T (m : ℤ) (i : ℕ+) := {j | S m i j < ⊤}
  have hT (m i) : MeasurableSet (T m i) ∧ P.toMeasure (T m i) = 1 := by
    have hm := measurableSet_lt (hS m i) (measurable_const (a := ⊤))
    exact ⟨hm, (mem_ae_iff_prob_eq_one hm).mp (threshold_finite P.toMeasure hc (htail m i))⟩
  let E := omegaStar γ (3 / c) (gridEvent B A k) S T
  obtain ⟨hEm, hEp, hsgn, hdil, hsub, hbound⟩ :=
    SpontaneousStochasticity.Event.event_limit_hull P hP (gridEvent B A k)
      hBA.2.2.1 hBA.2.2.2.1 S T hlog hlogfull hT
  have hE : E ⊆ gridEvent B A k := fun _ h => (hsub h).1
  obtain ⟨hreg, L, hL, hprem, hcont, hlim, hK, _, hstarts⟩ :=
    select_on_grid ht hdim hsmall hcg hk hBA hE hEm hEp hsgn hs
  refine ⟨E, hreg, hsgn, L, ⟨hEm, hEp, hsgn, hdil, hreg, hbound⟩, hL, hprem,
    ⟨fun j => ⟨hstarts j, hcont j⟩, hlim, hK⟩, ?_, selected_measurable hv hdim hsmall hreg L hL⟩
  · intro j
    let j' : E := ⟨ShellField.negateSequence j.1, (hsgn j.1).2 j.2⟩
    obtain ⟨K, hKM, _⟩ := hK j
    obtain ⟨J, hJM, _⟩ := hK j'
    let : NeZero d := ⟨by omega⟩
    have hEB : E ⊆ B := fun _ h => (hE h).1
    have hpair := occupation_pairing ho hdim hsmall hBA.1 hEB hreg hsgn L hL j
    intro t f g hf hgc
    obtain ⟨hi, _, hp, hI⟩ := hd d hdim (L j) (L j') (markov_of_strong hKM)
      (markov_of_strong hJM) hpair t f g hf hgc
    exact ⟨hi, hp, hI⟩

/-- Proposition 8.1. The grid and all finite literal thresholds survive on a
sign and dilation invariant full event carrying the polar selected laws. -/
theorem commonEvent (hx : cubeExitsStmt) (hg : exitGridStmt)
    (ht : gridTightStmt) (hp : polarEventStmt)
    (hs : Selection.sampleSelectionUniformStmt) : commonEventStmt := by
  intro d hd cstar hc
  obtain ⟨g₁, p, b, D, c, C, hb, hD, hc', he⟩ := uniform_exits hx d hd cstar hc
  obtain ⟨g₂, hg₂⟩ := hg d hd cstar hc
  obtain ⟨g₃, hg₃⟩ := hp d hd cstar hc
  let g := min g₁.1 (min g₂.1 g₃.1)
  have hg₁ : g ≤ g₁.1 := min_le_left _ _
  refine ⟨⟨g, lt_min g₁.2.1 (lt_min g₂.2.1 g₃.2.1), hg₁.trans g₁.2.2⟩,
    p, b, D, 3 / c, hb, hD, by positivity, ?_⟩
  intro γ hγ hsmall
  have h₂ : γ ≤ g₂.1 := hγ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : γ ≤ g₃.1 := hγ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨cg, k, hcg, hk, hgrid⟩ := hg₂ γ ⟨hγ.1, h₂⟩
  refine ⟨cg, k, hcg, hk, ?_⟩
  intro P hP S
  obtain ⟨B, A, hBA⟩ := hgrid P hP
  obtain ⟨hexit, hthreshold⟩ := he γ ⟨hγ.1, hγ.2.trans hg₁⟩ P hP
  refine ⟨hexit, B, A, hBA, ?_⟩
  let E := selectionSymmetryHull γ (gridEvent B A k)
  obtain ⟨hEm, hEp, hE, hsgn, _⟩ :=
    SelectionGrid.selectionSymmetryHullStmt_cond γ cstar P hP (gridEvent B A k)
      hBA.2.2.1 hBA.2.2.2.1
  obtain ⟨hreg, L, _, _, hcont, hlim, hK, hjoint, _⟩ :=
    select_on_grid ht hd hsmall hcg hk hBA hE hEm hEp hsgn hs
  obtain ⟨F, hFE, _, hFm, hFp, hpolar⟩ :=
    hg₃ γ ⟨hγ.1, h₃⟩ P hP E hreg L hlim
  obtain ⟨hlog, hlogfull⟩ := SpontaneousStochasticity.Event.event_threshold_log_bound P S c C hc'
    (fun m i => (hthreshold m i).1) (fun m i => (hthreshold m i).2.1)
  let T (m : ℤ) (i : ℕ+) := {j | S m i j < ⊤}
  have hT (m i) : MeasurableSet (T m i) ∧ P.toMeasure (T m i) = 1 := by
    have hm := measurableSet_lt (hthreshold m i).1 (measurable_const (a := ⊤))
    exact ⟨hm, (mem_ae_iff_prob_eq_one hm).mp (hthreshold m i).2.2⟩
  let U := omegaStar γ (3 / c) F S T
  obtain ⟨hUm, hUp, hUs, hUd, hsub, hbound⟩ :=
    SpontaneousStochasticity.Event.event_limit_hull P hP F hFm hFp S T hlog hlogfull hT
  have hUF : U ⊆ F := fun _ h => (hsub h).1
  have hUE := hUF.trans hFE
  let e (j : U) : E := ⟨j.1, hUE j.2⟩
  refine ⟨U, hUE.trans hreg, fun j => L (e j),
    ⟨hUm, hUp, hUs, hUd, hUE.trans hreg, hbound⟩, hUE.trans hE,
    fun _ hj m i => mem_iInter.mp (mem_iInter.mp (hsub hj).2 m) i,
    ⟨hUs, hUm, hUp, fun j => hlim.2.2.2 (e j)⟩, ?_⟩
  intro j V
  exact ⟨⟨hcont (e j), hjoint (e j), hK (e j), (hpolar (e j) (hUF j.2)).2⟩, trivial⟩

/-- Theorem 1.1. The selected family and polarity give the quenched path laws
and their compact-uniform convergence. -/
theorem quenchedPathSelection (hv : viscousLawsStmt) (he : centeredExitEventExistsStmt)
    (hg : exitGridStmt) (ht : gridTightStmt)
    (ho : Interfaces.Occupation.occupationModulusIStmt) (hdual : dualityStmt)
    (hp : polarEventStmt) (hs : Selection.sampleSelectionUniformStmt) (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : MetricSpace (ContinuousPath (Vec d)) :=
      TopologicalSpace.metrizableSpaceMetric _
    ∃ gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32},
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        ∃ viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d,
          (∀ j nu, IsViscousPathFamily ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
            j nu (viscous j nu)) ∧
          ∃ (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d),
            SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
            @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) ∧
            ∀ j : A,
              Continuous (L j) ∧
              (∃ K : SubMarkovKernelSemigroup (Vec d),
                IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
              (∀ E : Set (Vec d), IsCompact E →
                ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
                  ∀ nu : {v : ℝ // 0 < v}, nu.1 < delta → ∀ x ∈ E,
                    levyProkhorovDist (viscous ⟨j.1, hAreg j.2⟩ nu x).toMeasure
                      (L j x).toMeasure < eps) ∧
              (∀ (x : Vec d) (T : ℝ≥0), 0 < T →
                ∀ w : C(Set.Icc (0 : ℝ≥0) T, Vec d),
                  (L j x).toMeasure
                    {p | ∀ t : Set.Icc (0 : ℝ≥0) T, p t.1 = w t} = 0) ∧
              ∀ x y : Vec d,
                (L j x).toMeasure {w | ∃ s : ℝ≥0, 0 < s ∧ w s = y} = 0 := by
  obtain ⟨g, h⟩ := selectedFamily hv he (selectionProp hv hg ht ho hdual hs) hp d hd cstar hcstar
  refine ⟨g, ?_⟩
  intro γ hγ P hP
  obtain ⟨V, hV, A, hA, L, ⟨hsgn, hm, hfull, huni⟩, hmeas, hL⟩ := h γ hγ P hP
  refine ⟨V, hV, A, hA, L, hsgn, hm, hfull, hmeas, fun j => ?_⟩
  obtain ⟨_, hcont, hK, hAtom, hPolar⟩ := hL j
  exact ⟨hcont, hK, huni j, hAtom, hPolar⟩

end SpontaneousStochasticity.Deductions.Event
