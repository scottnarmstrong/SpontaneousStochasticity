module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.LocalPairing.Normalization
import SpontaneousStochasticity.BlockExpansion.LocalPairing.Objective
import SpontaneousStochasticity.Tiling.Transpose
import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-! # A single outer-cube ellipticity bound for the full pairing supremum -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalPairing

open Homogenization Homogenization.Book.Ch02 MeasureTheory Pairing CoarseObservables Tiling
open scoped ENNReal

variable {d : ℕ}

private theorem transpose_eq (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (z : Vec d)
    (ω : ShellSequence d) (Q : TriadicCube d) (s : {w : ℝ // 0 < w}) :
    relativeCoarseEllipticity Q (centeredFamily ν r z true ω) (1 / 4) s =
      relativeCoarseEllipticity Q (centeredFamily ν r z false ω) (1 / 4) s := by
  let a := centeredFamily ν r z false ω
  have he : TriadicCoeffFamily.AEEq (centeredFamily ν r z true ω) (tilingTransposeFamily a) := by
    intro W
    apply Filter.Eventually.of_forall
    intro x
    rw [tilingTransposeFamily, CoeffOn.transpose_apply]
    change _ = (((centeredFamily ν r z false ω).coeffOn W).toCoeffField x).transpose
    unfold centeredFamily
    rw [Blocksetup.block_centeredCoeff_apply ν z _ _ W x,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    rfl
  refine Eq.trans ?_ (tiling_Z_transpose Q a (1 / 4) s)
  unfold relativeCoarseEllipticity
  rw [LambdaSq_eq_ofAEEq he, lambdaSq_eq_ofAEEq he]

private theorem index_bound [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (s : {w : ℝ // 0 < w}) :
    0 ≤ relativeCoarseEllipticity Q a (1 / 4) s ∧
    relativeCoarseEllipticity Q a (1 / 4) s ≤ relativeCoarseEllipticity Q a (1 / 32) s := by
  have hq : (Book.Ch02.MultiscaleExponent.finite 1).IsAdmissible := by
    norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible]
  have hs : 0 < s.1 := s.2
  have ht : (0 : ℝ) < 1 / 32 := by norm_num
  have hts : (1 : ℝ) / 32 < 1 / 4 := by norm_num
  unfold relativeCoarseEllipticity
  exact ⟨add_nonneg
      (mul_nonneg (inv_nonneg.mpr hs.le) (LambdaSq_nonneg Q a (ht.trans hts) hq))
      (mul_nonneg hs.le (inv_nonneg.mpr (lambdaSq_nonneg Q a (ht.trans hts) hq))),
    add_le_add (mul_le_mul_of_nonneg_left (LambdaSq_antitone Q a ht hts hq) (inv_nonneg.mpr hs.le))
      (mul_le_mul_of_nonneg_left
        (inv_anti₀ (lambdaSq_pos Q a ht hq) (lambdaSq_mono Q a ht hts hq)) hs.le)⟩

private theorem factor_bound {C X Y : ℝ} (hC : 0 < C) (hX : 0 ≤ X) (hXY : X ≤ Y) (d : ℕ) :
    ENNReal.ofReal (C * X ^ 2) * ENNReal.ofReal (3 * d + 1) ≤
      ENNReal.ofReal (C * (3 * d + 1)) * ‖Y‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal (hX.trans hXY), ← ENNReal.ofReal_pow (hX.trans hXY),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_right_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hX hXY 2) (by positivity))

/-- Uniformly over the normalized pairs of either sign, the inner energy
norm is bounded by the square of the forward ellipticity at index 1/32. -/
private theorem energy_bound [NeZero d] (hc : cutoffCaccioppoliStmt) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
      0 < γ → ∀ (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (z : Vec d) (ω : OmegaReg d γ)
        (β : ℝ), 0 ≤ β → β ≤ 1 / 4 → ∀ adj : Bool,
      let s := effectiveDiffusivity P hP r ν
      let k := pairingLocalCutoffField r z ω.1
      let Z := relativeCoarseEllipticity (originCube d (r + 1))
        (centeredFamily ν r z false ω.1) (1 / 32) s
      ∀ p : LocalPairingSolution r β ν s (if adj then pairingAdjoint k else k),
        energy ν s (cube z r) p.1.1.grad ≤ ENNReal.ofReal K * ‖Z‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := hc d hd
  refine ⟨C * (3 * d + 1), by positivity, ?_⟩
  intro γ cstar P hP hγ ν r z ω β hβ₀ hβ adj s k Z p
  have hu := p.2
  obtain ⟨hF, hdata⟩ := normalized_data hd hβ₀ (hβ.trans (by norm_num)) s.2 hu
  have he := h γ cstar P hP ν r r le_rfl β hβ₀ hβ z adj ω.1 p.1.1 p.1.2
    ⟨hF, physical_equation hγ ω ν adj hu⟩
  refine he.trans ((mul_le_mul_right hdata _).trans ?_)
  have hz := index_bound (originCube d (r + 1)) (centeredFamily ν r z false ω.1) s
  cases adj
  · exact factor_bound hC hz.1 hz.2 d
  · rw [transpose_eq]
    exact factor_bound hC hz.1 hz.2 d

/-- The same fourth power of the ellipticity controls every admissible test
and both solution variables, hence also the score in Lemma 4.16. -/
theorem score_bound [NeZero d] (hc : cutoffCaccioppoliStmt) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (γ cstar : ℝ) (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
      0 < γ → ∀ (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (z : Vec d) (ω : OmegaReg d γ)
        (R : ℝ), 0 ≤ R * Real.sqrt γ → R * Real.sqrt γ ≤ 1 / 4 →
      let s := effectiveDiffusivity P hP r ν
      let Z := relativeCoarseEllipticity (originCube d (r + 1))
        (centeredFamily ν r z false ω.1) (1 / 32) s
      localPairingRandomScore hP R r ν z ω.1 ≤ ENNReal.ofReal K * ‖Z‖ₑ ^ 4 := by
  obtain ⟨A, hA, h⟩ := energy_bound hc hd
  refine ⟨A ^ 2, by positivity, ?_⟩
  intro γ cstar P hP hγ ν r z ω R hβ₀ hβ s Z
  have hb := h γ cstar P hP hγ ν r z ω _ hβ₀ hβ
  refine iSup_le fun φ => iSup_le fun u => iSup_le fun v => ?_
  refine (objective_le_energy ν.2 s.2 φ u.1.1 v.1.1).trans
    ((mul_le_mul' (hb false u) (hb true v)).trans_eq ?_)
  change (ENNReal.ofReal A * ‖Z‖ₑ ^ 2) * (ENNReal.ofReal A * ‖Z‖ₑ ^ 2) = _
  rw [← sq, mul_pow, ← pow_mul, ENNReal.ofReal_pow hA.le, show 2 * 2 = (4 : ℕ) by decide]

end SpontaneousStochasticity.BlockExpansion.LocalPairing
