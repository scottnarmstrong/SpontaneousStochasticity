module

public import SpontaneousStochasticity.Deductions.Results.Exits
import SpontaneousStochasticity.Deductions.Invariance.Sample
import SpontaneousStochasticity.SelectionGrid.CubeLimits

/-! # Selection on the common invariant event -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Filter Homogenization MarkovProcess MeasureTheory Set PathResults Viscous
open Interfaces.Event Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov
open Interfaces.Tight
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal Topology

/-- Proposition 2.7. Moving starts and arbitrary positive viscosities tending to zero select a
unique limit; on a full sign and dilation invariant regular event the selected families have
convergent killed resolvents, compact tightness, Feller strong Markov laws, duality and joint
measurability. -/
theorem selection :
    (∀ (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32)
      (j : OmegaReg d γ),
      killedResolventsConverge hd hg j → viscousTightFromCompacts hd hg j →
      ∃ L : Family d, isSelectedPathLaw hd hg j L ∧
        ∀ (x : Vec d) (xn : ℕ → Vec d) (ν : ℕ → Ioi (0 : ℝ)),
          Tendsto xn atTop (𝓝 x) → Tendsto (fun n => (ν n).1) atTop (𝓝 (0 : ℝ)) →
          Tendsto (fun n => livePathLawFor hd hg j (ν n) (xn n)) atTop (𝓝 (L x))) ∧
    ∀ (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ), 0 < cstar →
      ∃ g : Ioc (0 : ℝ) (1/32), ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1),
        let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
          ∃ (E : Set (ShellSequence d)) (hE : E ⊆ OmegaReg d γ)
            (hsign : SignInvariant E) (L : E → Family d),
            MeasurableSet E ∧ P.toMeasure E = 1 ∧
            (∀ m : ℤ, Shell.dilate γ m ⁻¹' E = E) ∧
            selectedOnEvent hd hg hE L ∧
            (∀ j : E, killedResolventsConverge hd hg ⟨j.1, hE j.2⟩ ∧
              viscousTightFromCompacts hd hg ⟨j.1, hE j.2⟩) ∧
            (∀ j : E,
              (∀ x, (L j x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) ∧
              Continuous (L j) ∧ selectedCompactUniform hd hg ⟨j.1, hE j.2⟩ (L j) ∧
              ∃ K : SubMarkovKernelSemigroup (Vec d),
                IsStrongMarkovPathFamily (L j) K ∧ K.IsFellerKernelSemigroup) ∧
            (∀ j : E, selectedLebesgueDuality (L j)
              (L ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩)) ∧
            @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) := by
  constructor
  · intro d hd γ hg j hkill ht
    obtain ⟨L, _, hL, _, _, _, hjoint, _⟩ := sampleSelection d hd γ hg j hkill ht
    refine ⟨L, hL, fun x xn ν hx hν => ?_⟩
    have hv : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
        ⟨hν, Eventually.of_forall fun n => (ν n).2⟩)
    exact (hjoint x).comp (hv.prodMk hx)
  · intro d hd cstar hcstar
    let : NeZero d := ⟨by omega⟩
    obtain ⟨g, p, b, C, a, hb, hC, ha, h⟩ := commonEvent d hd cstar hcstar
    refine ⟨g, ?_⟩
    intro γ hγ hg P hP
    obtain ⟨c, k, hc, hk, hgrid⟩ := h γ hγ
    obtain ⟨_, B, A, hBA, E, hE, L, hfinal, hsub, _, hlim, hselected⟩ := hgrid P hP
    have hsign := hfinal.2.2.1
    have hL := Invariance.canonical_selected hd hg hlim
    have hEB : E ⊆ B := fun _ hj => (hsub hj).1
    refine ⟨E, hE, hsign, L, hfinal.1, hfinal.2.1, hfinal.2.2.2.1, hL, ?_, ?_, ?_,
      Event.selected_measurable viscousLaws hd hg hE L hL⟩
    · intro j
      exact ⟨SelectionGrid.gridKilledResolventsConverge hd hg hBA.1 _ (hEB j.2),
        gridTight d hd γ hg c k hc hk _ (hBA.2.2.2.2 _ (hsub j.2)) false⟩
    · intro j
      obtain ⟨hcont, _, hK, _⟩ := (hselected j).1
      obtain ⟨K, hKM, hKF⟩ := hK
      exact ⟨hKM.2.2.1, hcont, hlim.2.2.2 j, K, hKM, hKF⟩
    · intro j
      let j' : E := ⟨ShellField.negateSequence j.1, (hsign j.1).2 j.2⟩
      obtain ⟨K, hKM, _⟩ := (hselected j).1.2.2.1
      obtain ⟨J, hJM, _⟩ := (hselected j').1.2.2.1
      have hpair := Event.occupation_pairing occupationModulusI hd hg hBA.1 hEB hE hsign L hL j
      intro t f g hf hgc
      obtain ⟨hi, _, hp, hI⟩ := duality d hd (L j) (L j')
        (Event.markov_of_strong hKM) (Event.markov_of_strong hJM) hpair t f g hf hgc
      exact ⟨hi, hp, hI⟩

end SpontaneousStochasticity.Deductions.Results
