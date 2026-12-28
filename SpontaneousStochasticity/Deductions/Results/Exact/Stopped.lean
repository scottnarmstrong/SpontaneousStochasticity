module

public import SpontaneousStochasticity.Deductions.Results.Exits
import SpontaneousStochasticity.Deductions.Invariance.Sample

/-! # Almost sure characterization by stopped tests -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set PathResults Viscous
open Interfaces.Gridselect Interfaces.Event Interfaces.Markov Interfaces.Oplimit
open Algsuperdiff.Frozen.Assumptions
open scoped Distributions ENNReal

/-- Proposition 2.8. On a single full event the selected law at every start and for either
sign is the unique law with that initial point satisfying all discounted stopped martingale
tests for the zero-viscosity killed resolvents. -/
theorem stoppedTestsAlmostSurely (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1),
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
        ∃ (E : Set (ShellSequence d)) (hE : E ⊆ OmegaReg d γ) (L : E → Family d),
          MeasurableSet E ∧ P.toMeasure E = 1 ∧ SignInvariant E ∧
          (∀ m : ℤ, Shell.dilate γ m ⁻¹' E = E) ∧ selectedOnEvent hd hg hE L ∧
          ∀ (j : E) (x : Vec d),
            let represents := fun (M : ℕ+) (lam : ℝ) (hlam : 0 < lam)
              (f : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ)) =>
                isZeroKilledResolvent hd hg ⟨j.1, hE j.2⟩ 0 (pow_pos zero_lt_three M.val)
                  ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val)
                    ⟨⇑f, f.continuous⟩) u
            (∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
              ∀ (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)),
                ∃! u, represents M lam hlam f u) ∧
            let Solves := fun law : PathLaw d =>
              law.toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 ∧
              ∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
                ∀ (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ)),
                  represents M lam hlam f u →
                    Martingale (stoppedPotentialProcess (triadicCube d M) lam u ⟨⇑f, f.continuous⟩)
                      ContinuousPath.canonicalFiltration law.toMeasure
            Solves (L j x) ∧ ∀ law, Solves law → law = L j x := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g, p, b, C, a, hb, hC, ha, h⟩ := commonEvent d hd cstar hcstar
  refine ⟨g, ?_⟩
  intro γ hγ hg P hP
  obtain ⟨c, k, hc, hk, hgrid⟩ := h γ hγ
  obtain ⟨_, B, A, hBA, E, hE, L, hfinal, hsub, _, hlim, _⟩ := hgrid P hP
  have hL := Invariance.canonical_selected hd hg hlim
  have hEB : E ⊆ B := fun _ hj => (hsub hj).1
  refine ⟨E, hE, L, hfinal.1, hfinal.2.1, hfinal.2.2.1, hfinal.2.2.2.1, hL, ?_⟩
  intro j x
  have hj : j.1 ∈ omegaCur γ (fun _ => univ) univ E univ := by
    simpa [omegaCur] using And.intro (hE j.2) j.2
  exact stoppedTests d hd γ hg P (fun _ => univ) B univ E univ hE L hfinal.2.2.1
    hL hlim.2.2.2 hBA.1 hEB j hj false x

end SpontaneousStochasticity.Deductions.Results
