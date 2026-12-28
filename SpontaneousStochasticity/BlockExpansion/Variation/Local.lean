module

public import SpontaneousStochasticity.BlockExpansion.Variation.Measurable
import SpontaneousStochasticity.LocalBlock.HolderClosure
import SpontaneousStochasticity.Perturb.HolderCalculus

/-! # Local estimates on the nested cubes of the expansion -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP) {β C : ℝ} {ζ : Vec d → ℝ}

noncomputable abbrev loadNorm (β : ℝ) (ω : ShellSequence d) :=
  loadSize b.m β b.s (b.Q 5) (b.load b.v ω)

noncomputable abbrev initial (β : ℝ) (f : ShellSequence d → Vec d → ℝ)
    (g : ShellSequence d → Vec d → Vec d) (ω : ShellSequence d) :=
  localSize b.m β b.ν b.s (b.Q 5) (f ω) (g ω) 0

noncomputable abbrev wSize (β : ℝ) := b.Y β 3 b.w b.dw (b.load b.v)
noncomputable abbrev rSize (β : ℝ) := b.Y β 3 b.remainder b.remainderGrad (b.load b.v)

noncomputable abbrev volumeCost (d : ℕ) := (((3 : ℝ)^2)^d) ^ ((1 / (2 : ℝ≥0∞)).toReal)

theorem volumeCost_pos (d : ℕ) : 0 < volumeCost d := by unfold volumeCost; positivity

theorem cubeProb_le (m : ℤ) :
    cubeProb (d := d) (m + 1) ≤ ENNReal.ofReal (((3 : ℝ)^2)^d) • cubeProb (m+3) := by
  have he : volume (cube (0 : Vec d) (m+3)) =
      ENNReal.ofReal (((3 : ℝ)^2)^d) * volume (cube (0 : Vec d) (m+1)) := by
    rw [cube_volume, cube_volume, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      show m + 3 = 2 + (m+1) by omega, zpow_add₀ (by norm_num), zpow_ofNat]
  unfold cubeProb
  rw [smul_smul, he, ENNReal.mul_inv (by left; positivity) (by left; finiteness),
    ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, one_mul]
  exact _root_.smul_le_smul_left _ (Measure.restrict_mono (cube_mono _ (by omega)) le_rfl)

theorem energy_restrict (g : Vec d → Vec d) :
    energy b.ν b.s (b.Q 1) g ≤ ENNReal.ofReal (volumeCost d) * energy b.ν b.s (b.Q 3) g := by
  unfold energy volumeCost
  rw [mul_left_comm, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) ENNReal.toReal_nonneg]
  exact mul_le_mul_right (eLpNorm_le_of_measure_le_smul (cubeProb_le b.m)) _

theorem load_finite {ω : ShellSequence d} (hβ : β ≤ 1/4) (hc : Continuous (b.load b.v ω))
    (hf : loadNorm b β ω < ∞) :
    pairingHolderSeminormOn (closure (b.Q 5)) (1-β) (HilbertVec.ofVec ∘ b.load b.v ω) < ∞ := by
  have hs : 0 < b.s := (effectiveDiffusivity P hP b.m b.ν).2
  have ho : pairingHolderSeminormOn (b.Q 5) (1-β) (HilbertVec.ofVec ∘ b.load b.v ω) < ∞ := by
    by_contra! h
    unfold loadNorm loadSize at hf
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hf
    exact lt_irrefl _ hf
  exact lt_of_le_of_lt (LocalBlock.localBlock_holderSeminorm_closure _ (by linarith) _
    ((HilbertVec.ofVecL d).continuous.comp hc).continuousOn ho) ho

/-- Defect and load terms in the flux estimate for the difference. -/
theorem flux_le {ω : ShellSequence d} {M D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hβ : β ≤ 1/4) (hc : Continuous (b.load b.v ω)) (hf : loadNorm b β ω < ∞)
    (hw : Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω))
    (hl : LocalBounds ζ b.m β b.ν b.s C M D 0 (b.a ω)) :
    ‖b.J ζ b.dw ω‖ₑ ≤
      ENNReal.ofReal C * (ENNReal.ofReal D * (ENNReal.ofReal (volumeCost d) * wSize b β ω)) +
      ENNReal.ofReal C * ((1 + ENNReal.ofReal D * ENNReal.ofReal D) * loadNorm b β ω) := by
  have hs : b.Q 1 ⊆ b.Q 5 := cube_mono _ (by omega)
  obtain ⟨u, _, hu, he⟩ := exact_representative (restrict_solves hw (cube_open _ _) hs)
  have ht := hl.2.1 u (b.load b.v ω)
    ⟨lt_of_le_of_lt (Perturb.perturb_holder_mono (closure_mono hs))
      (load_finite b hβ hc hf), he⟩
  rw [hu, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC,
    ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one, pow_two,
    ENNReal.ofReal_mul hD, mul_assoc, mul_assoc (ENNReal.ofReal C) (1 + _)] at ht
  refine ht.trans (add_le_add (mul_le_mul_right (mul_le_mul_right ?_ _) _)
    (mul_le_mul_right (mul_le_mul_right ?_ _) _))
  · exact (energy_restrict b _).trans (mul_le_mul_right le_self_add _)
  · exact mul_le_mul_right (Perturb.perturb_holder_mono hs) _

/-- Quantitative commutator estimate for the upper stationary potential. -/
theorem commutator_le (hk : smoothSkewStmt) (hd : 2 ≤ d) (hζ : IsKernel ζ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      {hP : ShellLaw d γ cstar P} (b : Expansion hP) (β : ℝ), 0 ≤ β → β ≤ 1/4 →
      ∀ ω, Solves (coeff b.ν (b.m+b.h) b.adj ω) (b.Q 5) (b.v ω) (b.dv ω) 0 →
      initial b β b.v b.dv ω < ∞ →
      ‖b.newFlux ζ b.dv ω - HilbertVec.ofVec
          (matVecMul (b.H ω 0) (smooth ζ b.m (b.dv ω) 0).toVec)‖ₑ ≤
        ENNReal.ofReal K * (gauge b ω * initial b β b.v b.dv ω) := by
  obtain ⟨K, hK, h⟩ := hk d hd ζ hζ
  refine ⟨K, hK, ?_⟩
  intro γ cstar P hP b β hb hβ ω hv ht
  obtain ⟨u, hu, hg, _⟩ := exact_representative
    (restrict_solves hv (cube_open (0 : Vec d) (b.m+1)) (cube_mono _ (by omega)))
  have hs : closure (b.Q 1) ⊆ b.Q 5 := closure_sub _ (by omega)
  have hy : ENNReal.ofReal ((3 : ℝ)^(-β * b.m)) *
      pairingHolderSeminormOn (b.Q 5) (1-β) (b.v ω) ≤ initial b β b.v b.dv ω :=
    le_trans le_self_add le_add_self
  have hf : pairingHolderSeminormOn (closure (b.Q 1)) (1-β) u.toFun < ∞ := by
    rw [hu]
    refine lt_of_le_of_lt (Perturb.perturb_holder_mono hs) ?_
    by_contra! htop
    rw [top_unique htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hy
    exact ht.not_ge hy
  have he := ((h b.m 1 0 β hb hβ _ (H_smooth b ω) (H_skew b ω)).2 u hf 0
    (cube_mono _ (by norm_num))).2
  dsimp only at he
  rw [hu, hg, ENNReal.ofReal_mul hK.le, mul_assoc, mul_assoc, ← mul_assoc (ENNReal.ofReal ((3 : ℝ)^b.m))] at he
  exact he.trans (mul_le_mul_right (mul_le_mul'
    (derivative_le b ω (cube_mono 0 (show b.m ≤ b.m+5 by omega)))
    ((mul_le_mul_right (Perturb.perturb_holder_mono (cube_mono 0 (show b.m ≤ b.m+5 by omega)))
      _).trans hy)) _)

theorem interior_le {ω : ShellSequence d} {M D : ℝ}
    (hβ : β ≤ 1/4) (hc : Continuous (b.load b.v ω)) (hf : loadNorm b β ω < ∞)
    (hr : Continuous (b.remainder ω))
    (hw : Solves (b.a ω) (b.Q 5) (b.remainder ω) (b.remainderGrad ω) (b.load b.v ω))
    (hl : LocalBounds ζ b.m β b.ν b.s C M D 0 (b.a ω)) :
    rSize b β ω ≤ ENNReal.ofReal M *
      (spatialL2 (b.Q 4) (smooth ζ b.m (b.remainderGrad ω)) +
        ENNReal.ofReal D * energy b.ν b.s (b.Q 5) (b.remainderGrad ω) + loadNorm b β ω) := by
  obtain ⟨u, hu, hg, he⟩ := exact_representative hw
  obtain ⟨v, hv, heq, hj⟩ := hl.2.2 3 (.inr rfl) u (b.load b.v ω)
    ⟨load_finite b hβ hc hf, he⟩
  rw [hu] at heq
  have he' : Set.EqOn v (b.remainder ω) (b.Q 3) :=
    Measure.eqOn_open_of_ae_eq heq (cube_open _ _) (hv.mono subset_closure) hr.continuousOn
  have hh : pairingHolderSeminormOn (b.Q 3) (1-β) (b.remainder ω) ≤
      pairingHolderSeminormOn (b.Q 3) (1-β) v := by
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
      iSup_le fun hxy => ?_
    rw [← he' hx, ← he' hy]
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
      (le_iSup_of_le hxy le_rfl))))
  rw [hg] at hj
  exact le_trans (add_le_add le_rfl (add_le_add (mul_le_mul_right hh _) le_rfl)) hj

end SpontaneousStochasticity.BlockExpansion.Variation
