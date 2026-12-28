module

public import SpontaneousStochasticity.Cellprob.CostStationarity
public import SpontaneousStochasticity.Cellprob.CenteredCostMoment
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # The uniform cost moments on translated cells, for both signs -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped ENNReal

/-- Lemma 10.2: moments of the costs of the cells. -/
theorem cellCost_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : ℝ) (_hgamma0 : 0 < gamma0) (hsmall : gamma0 ≤ 1 / 32),
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hg0 : gamma ≤ gamma0) (p : ℝ), 1 ≤ p →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d gamma cstar P)
            (m : ℤ) (z : Vec d) (nu : {v : ℝ // 0 < v}),
            let hgamma := ⟨hg, hg0.trans hsmall⟩
            let rγ := (3 : ℝ) ^ (gamma * (m : ℝ))
            (∫⁻ j : OmegaReg d gamma,
              ENNReal.ofReal (rγ * cellCostAt hgamma j m z nu) ^ p +
                ENNReal.ofReal (rγ * cellCostAt hgamma (Gauge.negateOmegaReg j) m z nu) ^ p
                  ∂Measure.comap Subtype.val P.toMeasure) ≤ C := by
  obtain ⟨g₀, hg₀, hs, hcenter⟩ := centeredCellCost_moment d hd cstar hcstar
  refine ⟨g₀, hg₀, hs, ?_⟩
  intro gamma hg hgamma p hp
  obtain ⟨C, hC, hM⟩ := hcenter gamma hg hgamma p hp
  refine ⟨C + C, ENNReal.add_lt_top.2 ⟨hC, hC⟩, ?_⟩
  intro P hP m z nu hγ rγ
  let mu : Measure (OmegaReg d gamma) := Measure.comap Subtype.val P.toMeasure
  let Q := originCube d m
  let U := cubeDomain Q
  let test (j : OmegaReg d gamma) :=
    ENNReal.ofReal (rγ * matrixNorm
      (Book.Ch02.sigmaStarInvCoarse U (Cellpair.anchoredCellCoeff hγ j U nu false))) ^ p
  let cost (j : OmegaReg d gamma) := ENNReal.ofReal (rγ * cellCostAt hγ j m z nu) ^ p
  have ht : Measurable test :=
    (ENNReal.measurable_ofReal.comp ((measurable_cellCost hγ Q nu false).const_mul rγ)).pow_const p
  have he : cost = test ∘ Gauge.translateOmegaReg z := by
    funext j
    rw [show cost j = ENNReal.ofReal (rγ * cellCostAt hγ j m z nu) ^ p from rfl,
      cellCostAt_eq_translatedSample]
    rfl
  have htran := cellprob_measurePreserving_translateOmegaReg P hP z
  have hneg := cellprob_measurePreserving_negateOmegaReg P hP
  have hcost : Measurable cost := he.symm ▸ ht.comp htran.measurable
  have hp0 : (∫⁻ j, cost j ∂mu) ≤ C := by
    rw [he]
    exact (htran.lintegral_comp ht).trans_le (hM P hP m nu)
  have hnegative : (∫⁻ j, cost (Gauge.negateOmegaReg j) ∂mu) ≤ C := by
    exact (hneg.lintegral_comp hcost).trans_le hp0
  change (∫⁻ j, cost j + cost (Gauge.negateOmegaReg j) ∂mu) ≤ C + C
  rw [lintegral_add_left hcost]
  exact add_le_add hp0 hnegative

end SpontaneousStochasticity.Cellprob
