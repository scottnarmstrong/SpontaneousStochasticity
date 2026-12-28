module

public import SpontaneousStochasticity.Grad.TruncationLimit
import SpontaneousStochasticity.Grad.WeakLimits

/-! # Passage to the unbounded stationary equation

Move the skew coefficient onto a bounded test before taking the weak
limit. The multiplication of the truncated coefficient by that test
converges strongly in (L^2).
-/

public section

namespace SpontaneousStochasticity.Grad

open Homogenization MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem skew_inner_move {K : HilbertVec d →L[ℝ] HilbertVec d}
    (hK : ∀ x, ⟪K x, x⟫_ℝ = 0) (x y : HilbertVec d) :
    ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ := by
  have h := hK (x + y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hK x, hK y, zero_add, add_zero,
    real_inner_comm x (K y)] at h
  linarith only [h]

private noncomputable def skewTestOperator
    (V : Lp (HilbertVec d) ∞ P.toMeasure) :
    Lp (HilbertVec d →L[ℝ] HilbertVec d) 2 P.toMeasure →L[ℝ] ShellGradientL2 P :=
  ((ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).holderL
    P.toMeasure 2 ∞ 2).flip V

private theorem skewTestOperator_ae {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d}
    (hK : MemLp K 2 P.toMeasure) {V : ShellSequence d → HilbertVec d}
    (hV : MemLp V ∞ P.toMeasure) :
    (skewTestOperator (hV.toLp V) (hK.toLp K) : ShellSequence d → HilbertVec d)
      =ᵐ[P.toMeasure] fun ω => K ω (V ω) := by
  filter_upwards [(ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).coeFn_holder
    (r := 2) (hK.toLp K) (hV.toLp V), hK.coeFn_toLp, hV.coeFn_toLp] with ω h₁ h₂ h₃
  change skewTestOperator (hV.toLp V) (hK.toLp K) ω = _ at h₁
  rw [h₁]
  change hK.toLp K ω (hV.toLp V ω) = _
  rw [h₂, h₃]

private theorem integral_skew_test_eq_inner
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d}
    (hK : MemLp K 2 P.toMeasure) (hskew : ∀ ω x, ⟪K ω x, x⟫_ℝ = 0)
    {V : ShellSequence d → HilbertVec d} (hV : MemLp V ∞ P.toMeasure)
    (ν : ℝ) (e : HilbertVec d) (F : ShellGradientL2 P) :
    (∫ ω, ⟪ν • (e + F ω) + K ω (e + F ω), V ω⟫_ℝ ∂P.toMeasure) =
      ⟪Lp.const 2 P.toMeasure e + F,
        ν • (hV.mono_exponent le_top : MemLp V 2 P.toMeasure).toLp V -
          skewTestOperator (hV.toLp V) (hK.toLp K)⟫_ℝ := by
  let e₀ : ShellGradientL2 P := Lp.const 2 P.toMeasure e
  let W := (hV.mono_exponent le_top : MemLp V 2 P.toMeasure).toLp V
  let T := skewTestOperator (hV.toLp V) (hK.toLp K)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add e₀ F, Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := e),
    Lp.coeFn_sub (ν • W) T, Lp.coeFn_smul ν W,
    (hV.mono_exponent le_top : MemLp V 2 P.toMeasure).coeFn_toLp, skewTestOperator_ae hK hV]
    with ω h₁ h₂ h₃ h₄ h₅ h₆
  change ⟪ν • (e + F ω) + K ω (e + F ω), V ω⟫_ℝ =
    ⟪(e₀ + F : ShellGradientL2 P) ω, (ν • W - T : ShellGradientL2 P) ω⟫_ℝ
  change (e₀ + F : ShellGradientL2 P) ω = e₀ ω + F ω at h₁
  change e₀ ω = e at h₂
  change (ν • W - T : ShellGradientL2 P) ω = (ν • W : ShellGradientL2 P) ω - T ω at h₃
  change (ν • W : ShellGradientL2 P) ω = ν • W ω at h₄
  change W ω = V ω at h₅
  change T ω = K ω (V ω) at h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, inner_add_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, skew_inner_move (hskew ω), sub_eq_add_neg]

private theorem memLp_smooth_test_top {g : ShellSequence d → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ ω, ‖g ω‖ ≤ B) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    MemLp (shellSmoothedGradient g ψ) ∞ P.toMeasure := by
  have hC := continuous_shellKernelGradient hψ
  have hK : Integrable (shellKernelGradient ψ) :=
    hC.integrable_of_hasCompactSupport (hasCompactSupport_shellKernelGradient hc)
  apply memLp_top_of_bound (measurable_shellKernelAverage hC.measurable hg).neg.stronglyMeasurable.aestronglyMeasurable
    (B * ∫ y, ‖shellKernelGradient ψ y‖)
  exact Eventually.of_forall fun ω => by
    change ‖-shellKernelAverage (shellKernelGradient ψ) g ω‖ ≤ _
    rw [norm_neg]
    exact norm_shellKernelAverage_le hK hB ω

/-- The limit of the truncated solutions satisfies the stationary equation
against all bounded smooth generators of the sub-σ-algebra. -/
theorem exists_shell_weak_gradient (hP : ShellLaw d gamma cstar P)
    (m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi})
    (ν : ℝ) (hν : 0 < ν) (e : HilbertVec d)
    {K : ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d}
    (hK : StronglyMeasurable K) (hK₂ : MemLp K 2 P.toMeasure)
    (hskew : ∀ ω x, ⟪K ω x, x⟫_ℝ = 0) (he : MemLp (fun ω => K ω e) 2 P.toMeasure) :
    ∃ F : shellPotentialSpace P m,
      ν * ‖F‖ ≤ ‖he.toLp (fun ω => K ω e)‖ ∧
      ∀ (g : ShellSequence d → ℝ), @Measurable _ _ m.1 _ g → (∃ B : ℝ, ∀ ω, ‖g ω‖ ≤ B) →
        ∀ ψ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          (∫ ω, ⟪ν • (e + ((F : ShellGradientL2 P) ω)) + K ω (e + ((F : ShellGradientL2 P) ω)),
            shellSmoothedGradient g ψ ω⟫_ℝ ∂P.toMeasure) = 0 := by
  let R (n : ℕ) := (n : ℝ) + 1
  let C := ‖he.toLp (fun ω => K ω e)‖ / ν
  let S := (shellPotentialSpace P m).toSubmodule
  let : CompleteSpace S := (shellPotentialSpace P m).isClosed.completeSpace_coe
  choose v hv hsolve using fun n : ℕ =>
    exists_shell_truncated_gradient hP m ν hν e hK hskew he (R n) (by dsimp [R]; positivity)
  have hC (n : ℕ) : ‖v n‖ ≤ C := (le_div_iff₀ hν).2 (by rw [mul_comm]; exact hv n)
  obtain ⟨F, φ, hφ, hF, hweak⟩ := exists_grad_weak_subseq (E := S) v C hC
  refine ⟨F, ?_, ?_⟩
  · have h := (le_div_iff₀ hν).1 hF
    rwa [mul_comm] at h
  intro g hg ⟨B, hB⟩ ψ hψ hc
  have hg' := hg.mono m.2 le_rfl
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  let W := shellSmoothedGradient g ψ
  have hW := memLp_smooth_test_top (P := P) hg' hB hψ' hc
  let W₂ := (hW.mono_exponent le_top : MemLp W 2 P.toMeasure).toLp W
  let WTop := hW.toLp W
  have hmem : W₂ ∈ shellPotentialSpace P m :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨g, ψ, B, hg, hB, hψ, hc, MemLp.coeFn_toLp _⟩)
  let V : S := ⟨W₂, hmem⟩
  let l := skewTestOperator WTop
  let Kₙ (n : ℕ) := (memLp_shellSkewTruncate_two (R n) hK₂).toLp
    (fun ω => shellSkewTruncate (R n) (K ω))
  let T (n : ℕ) := ν • W₂ - l (Kₙ n)
  let T₀ := ν • W₂ - l (hK₂.toLp K)
  have ht : Tendsto (fun n => T (φ n)) atTop (𝓝 T₀) := by
    have hk := (tendsto_shellSkewTruncate_two hK₂).comp hφ.tendsto_atTop
    exact tendsto_const_nhds.sub (l.continuous.continuousAt.tendsto.comp hk)
  let e₀ : ShellGradientL2 P := Lp.const 2 P.toMeasure e
  have hvweak (L : ShellGradientL2 P →L[ℝ] ℝ) :
      Tendsto (fun n => L (e₀ + (v (φ n) : ShellGradientL2 P))) atTop (𝓝 (L (e₀ + F))) := by
    simp only [map_add]
    exact tendsto_const_nhds.add (hweak (L.comp S.subtypeL))
  have hvbound (n : ℕ) : ‖e₀ + (v (φ n) : ShellGradientL2 P)‖ ≤ ‖e₀‖ + C :=
    (norm_add_le _ _).trans (add_le_add le_rfl (hC (φ n)))
  have hp := tendsto_grad_inner_of_weak_strong hvbound hvweak ht
  have hzero (n : ℕ) : ⟪e₀ + (v (φ n) : ShellGradientL2 P), T (φ n)⟫_ℝ = 0 := by
    let j := φ n
    have hs (ω : ShellSequence d) (x : HilbertVec d) :
        ⟪shellSkewTruncate (R j) (K ω) x, x⟫_ℝ = 0 := by
      change ⟪shellSkewCutoff (‖K ω‖ / R j) • K ω x, x⟫_ℝ = 0
      rw [real_inner_smul_left, hskew, mul_zero]
    have h := integral_skew_test_eq_inner (memLp_shellSkewTruncate_two (R j) hK₂) hs hW ν e (v j)
    change _ = ⟪e₀ + (v j : ShellGradientL2 P), T j⟫_ℝ at h
    rw [← h, ← hsolve j V]
    apply integral_congr_ae
    filter_upwards [((hW.mono_exponent le_top : MemLp W 2 P.toMeasure).coeFn_toLp)] with ω hω
    exact congrArg (fun z => ⟪ν • (e + (v j : ShellGradientL2 P) ω) +
      shellSkewTruncate (R j) (K ω) (e + (v j : ShellGradientL2 P) ω), z⟫_ℝ) hω.symm
  have hlim : ⟪e₀ + (F : ShellGradientL2 P), T₀⟫_ℝ = 0 :=
    tendsto_nhds_unique hp (tendsto_const_nhds.congr (fun n => (hzero n).symm))
  exact (integral_skew_test_eq_inner hK₂ hskew hW ν e F).trans hlim

end SpontaneousStochasticity.Grad
