module

public import SpontaneousStochasticity.BlockExpansion.Variation.Local
public import SpontaneousStochasticity.BlockExpansion.Variation.Projection

/-! # Common range of the moment estimates in Proposition 5.1 -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP)

noncomputable abbrev width := Real.sqrt (γ * b.h)

theorem sqrt_le_width (hg : 0 < γ) : Real.sqrt γ ≤ width b :=
  Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le (by exact_mod_cast b.lower))

theorem width_sq (hg : 0 < γ) : width b * width b ≤ Real.sqrt γ := by
  have hh : (1 : ℝ) ≤ b.h := by exact_mod_cast b.lower
  have hs := Real.sqrt_pos.mpr hg
  rw [width, Real.mul_self_sqrt (mul_nonneg hg.le (zero_le_one.trans hh))]
  calc
    _ ≤ γ * (Real.sqrt γ)⁻¹ := mul_le_mul_of_nonneg_left b.upper hg.le
    _ = _ := by
      rw [← div_eq_mul_inv, div_eq_iff hs.ne', Real.mul_self_sqrt hg.le]

theorem width_le (hg : 0 < γ) (hg' : γ ≤ 1) : width b ≤ 1 := by
  have h := (width_sq b hg).trans (Real.sqrt_le_one.mpr hg')
  nlinarith only [h]

theorem axis_unit (i : Fin d) : Book.Ch02.vecNorm (basisVec i) = 1 := by
  have hsq : Book.Ch02.vecNorm (basisVec i) ^ 2 = 1 := by
    rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec]
  nlinarith [Book.Ch02.vecNorm_nonneg (basisVec i)]

noncomputable abbrev defectCost (L : ℝ) := L * 48^2
noncomputable abbrev shellCost (S : ℝ) := S * Real.sqrt 64

/-- The estimates at a fixed pair of cutoffs, with their separate constants.
Only the estimates for the exponents used below are retained. -/
structure Data (β : ℝ) (ζ : Vec d → ℝ) (W L B U S : ℝ) : Prop where
  positive : 0 < γ
  small : γ ≤ 1
  beta : β ≤ 1/4
  equation : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω)
  load : Bound P 24 (W * Real.sqrt γ) (loadNorm b β)
  identity : NegProjection P (fun ω => smooth ζ b.m (b.dw ω) 0)
    (fun ω => b.J ζ b.dw ω + orientation b.adj • b.newFlux ζ b.dv ω)
  smooth_w : Moment P 24 (W * width b) (fun ω => smooth ζ b.m (b.dw ω) 0)
  size : Bound P 16 (W * width b) (wSize b β)
  estimates : ∃ M D : ShellSequence d → ℝ,
    (∀ ω, 1 ≤ M ω ∧ 0 ≤ D ω) ∧ Moment P 64 L M ∧
    Moment P 48 (defectCost L * Real.sqrt γ) D ∧
    ∀ᵐ ω ∂P.toMeasure, LocalBounds ζ b.m β b.ν b.s L (M ω) (D ω) 0 (b.a ω)
  old : Bound P 32 B (initial b β b.u b.du)
  top : Bound P 32 B (initial b β b.v b.dv)
  axes : ∀ i, Bound P 32 B (initial b β (b.basis i) (axis b i))
  smooth_u : Moment P 24 (U * Real.sqrt γ)
    (fun ω => smooth ζ b.m (b.du ω) 0 - HilbertVec.ofVec b.e)
  smooth_axis : ∀ i x, Moment P 24 (U * Real.sqrt γ)
    (fun ω => smooth ζ b.m (axis b i ω) x - HilbertVec.ofVec (basisVec i))
  deriv : Bound P 64 (shellCost S * Real.sqrt γ) (gauge b)
  value : Bound P 64 (shellCost S * width b) (supH b)

/-- A single threshold suffices for all slopes and both orientations. -/
theorem common_data (hp : projectedDifferenceStmt) (hs : shellMomentsStmt)
    (hl : localEstimatesStmt) (hb : belowCutoffStmt) (hu : mollifiedGradientStmt)
    (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) (hd : 2 ≤ d) [NeZero d]
    (R : ℝ) (hR : isCutoffPairingRegularityConstant d cstar R)
    (ζ : Vec d → ℝ) (hζ : IsKernel ζ) :
    ∃ W L B U S δ : ℝ, 0 < W ∧ 0 < L ∧ 0 < B ∧ 0 < U ∧ 0 < S ∧
      0 < δ ∧ δ ≤ 1/32 ∧ R * Real.sqrt δ ≤ 1/4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (b : Expansion hP), 0 ≤ R * Real.sqrt γ ∧ Data b (R * Real.sqrt γ) ζ W L B U S := by
  obtain ⟨W, w, hW, hw, hw', hwR, h₁⟩ := hp d cstar hc hd R hR ζ hζ
  obtain ⟨L, l, hL, hl', _, _, h₂⟩ := hl d cstar hc hd R hR ζ hζ
  obtain ⟨B, a, hB, ha, _, _, h₃⟩ := hb d cstar hc hd R hR
  obtain ⟨U, u, hU, hu', _, h₄⟩ := hu d cstar hc hd ζ hζ
  obtain ⟨S, s, hS, hs', _, h₅⟩ := hs d cstar hd hc
  obtain ⟨_, _, _, _, _, hr, _⟩ := hR
  have hr' := zero_le_one.trans hr
  let δ := min (min (min (min w l) a) u) s
  have hδ : δ ≤ w := by simp [δ, min_le_iff]
  refine ⟨W,L,B,U,S,δ,hW,hL,hB,hU,hS,by unfold δ; positivity, hδ.trans hw',
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) hr').trans hwR, ?_⟩
  intro γ hg hγ P hP b
  have hg1 : γ ≤ 1 := (hγ.trans (hδ.trans hw')).trans (by norm_num)
  have hβ : R * Real.sqrt γ ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hγ.trans hδ)) hr').trans hwR
  obtain ⟨hwe, hwf, hwi, hws, hwy⟩ := h₁ γ hg (hγ.trans hδ) P hP b
  have hlocal := h₂ γ hg (hγ.trans (by simp [δ, min_le_iff])) P hP b.m b.ν 0
  have hinit := h₃ γ hg (hγ.trans (by simp [δ, min_le_iff])) P hP b.ν b.m
  have hm := hinit b.m le_rfl (by simp) b.adj
  have hn := hinit (b.m+b.h) (by have := b.lower; omega) (by simpa using b.upper) b.adj
  have hsm := h₄ γ hg (hγ.trans (by simp [δ, min_le_iff])) P hP b.m b.ν b.adj
  have hh : (b.h : ℝ) ≤ γ⁻¹ := by
    apply b.upper.trans
    apply inv_anti₀ hg
    nlinarith only [hg, hg1, Real.sq_sqrt hg.le, Real.sqrt_nonneg γ]
  obtain ⟨hD, hV⟩ := h₅ γ hg (hγ.trans (min_le_right _ _)) P hP b.ν 64 (by norm_num)
    b.m b.h (b.m+5) b.lower hh le_rfl 0
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64), ← mul_assoc] at hD
  rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64), ← mul_assoc] at hV
  refine ⟨mul_nonneg hr' (Real.sqrt_nonneg _), hg, hg1, hβ, hwe, ⟨by positivity, hwf⟩,
    hwi, hws 0, ⟨by unfold width; positivity, hwy⟩, ?_,
    ⟨hB.le, (hm b.e b.unit).2 b.u b.old 0⟩, ⟨hB.le, (hn b.e b.unit).2 b.v b.top 0⟩,
    fun i => ⟨hB.le, (hm _ (axis_unit i)).2 _ (b.axes i) 0⟩,
    hsm b.e b.unit 0, fun i => hsm _ (axis_unit i),
    ⟨by unfold shellCost; positivity, hD⟩, ⟨by unfold shellCost width; positivity, hV⟩⟩
  obtain ⟨M, D, _, _, h0, hM, hD, he⟩ := hlocal
  exact ⟨M,D,h0,hM,hD 48 (by norm_num), he.mono fun _ h => h b.adj⟩

end SpontaneousStochasticity.BlockExpansion.Variation
