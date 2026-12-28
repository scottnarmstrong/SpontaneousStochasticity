module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
public import SpontaneousStochasticity.BlockExpansion.Smoothed.Size
import SpontaneousStochasticity.BlockExpansion.Smoothed.Equation
import SpontaneousStochasticity.LocalBlock.HolderClosure
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The initial load and the increment of the smoothed flux -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Pairing Interfaces.Blocksetup Algsuperdiff.Frozen.Assumptions Book.Ch02
open scoped Matrix.Norms.Elementwise

variable {hP : ShellLaw d γ cstar P} (b : Expansion hP)

private theorem origin_le (ω : ShellSequence d) :
    ENNReal.ofReal (matrixOperatorNorm (b.H ω 0)) ≤ supValue b ω := by
  let f := fun x => matrixOperatorNorm (b.H ω x)
  have hc : Continuous f := ShellField.continuous_matrixOperatorNorm.comp
    (increment_smooth b ω).continuous
  let g := fun x => ‖f x‖ₑ
  have hg : Continuous g := hc.enorm
  let U := b.Q 5
  let B := supValue b ω
  have he : (fun x => min (g x) B) =ᵐ[volume.restrict U] g := by
    have hh : ∀ᵐ x ∂volume.restrict U, g x ≤ B := by
      unfold B supValue
      rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
      exact enorm_ae_le_eLpNormEssSup f _
    exact hh.mono fun _ hx => min_eq_left hx
  have ho : (0 : Vec d) ∈ U := by
    unfold U Expansion.Q cube
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have h := Measure.eqOn_open_of_ae_eq he (Resolvent.killed_openCube_domain 0 _).isOpen
    (hg.min continuous_const).continuousOn hg.continuousOn ho
  have hl : g 0 ≤ B := min_eq_left_iff.mp h
  simpa only [g, f, Real.enorm_eq_ofReal_abs, abs_of_nonneg (matrixOperatorNorm_nonneg _)]
    using hl

private theorem load_identity (β : ℝ) (ω : ShellSequence d) (h0 : b.v ω 0 = 0) :
    load b β ω = loadSize b.m β 1 (b.Q 5)
      (fun x => (b.v ω x - b.v ω 0) • blockColumnDivergence (b.H ω) x) := by
  let f := fun x => b.v ω x • blockColumnDivergence (b.H ω) x
  let c := orientation b.adj * b.s
  have h : HilbertVec.ofVec ∘ b.load b.v ω = c • (HilbertVec.ofVec ∘ f) := by
    funext x
    change HilbertVec.ofVec ((c * b.v ω x) • _) = c • HilbertVec.ofVec (f x)
    rw [mul_smul]
    exact (HilbertVec.ofVecL d).map_smul c (f x)
  have ha : |c| = b.s := by
    rw [show c = orientation b.adj * b.s from rfl, abs_mul, abs_of_pos (s_pos b)]
    simp [orientation, apply_ite abs]
  have hs : pairingHolderSeminormOn (b.Q 5) (1-β) (c • (HilbertVec.ofVec ∘ f)) =
      ENNReal.ofReal b.s * pairingHolderSeminormOn (b.Q 5) (1-β) (HilbertVec.ofVec ∘ f) := by
    simp only [pairingHolderSeminormOn, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
      ha, mul_div_assoc, ENNReal.ofReal_mul (s_pos b).le, ENNReal.mul_iSup]
  unfold load loadSize
  rw [h, hs, ← mul_assoc, ← ENNReal.ofReal_mul (by have := s_pos b; positivity),
    mul_comm b.s⁻¹, mul_assoc, inv_mul_cancel₀ (s_pos b).ne', mul_one, inv_one, one_mul, h0]
  simp only [sub_zero, f]

private theorem matrix_bound (A : Mat d) (g : HilbertVec d) :
    ‖HilbertVec.ofVec (matVecMul A g.toVec)‖ₑ ≤ ENNReal.ofReal (matrixOperatorNorm A) * ‖g‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (matrixOperatorNorm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm A g.toVec)

private theorem commutator_bound {ζ : Vec d → ℝ} {β C : ℝ} (hC : 0 < C) (ω : ShellSequence d)
    (hg : ‖smooth ζ b.m (b.dv ω) 0‖ₑ ≤ ENNReal.ofReal C * seminorm b β (cube 0 b.m) ω)
    (he : ‖b.newFlux ζ b.dv ω - HilbertVec.ofVec (matVecMul (b.H ω 0)
      (smooth ζ b.m (b.dv ω) 0).toVec)‖ₑ ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ b.m) *
        eLpNorm (fun y => ShellField.matrixDerivativeNorm (fderiv ℝ (b.H ω) y))
          ∞ (volume.restrict (cube 0 b.m)) * seminorm b β (cube 0 b.m) ω) :
    ‖b.newFlux ζ b.dv ω‖ₑ ≤ ENNReal.ofReal C * ((gauge b ω + supValue b ω) * initial b β ω) := by
  let g := smooth ζ b.m (b.dv ω) 0
  let v := HilbertVec.ofVec (matVecMul (b.H ω 0) g.toVec)
  have hsub : cube (0 : Vec d) b.m ⊆ b.Q 5 := cube_mono (by omega)
  have hn := seminorm_le b β ω hsub
  have hd : ENNReal.ofReal ((3 : ℝ) ^ b.m) *
      eLpNorm (fun y => ShellField.matrixDerivativeNorm (fderiv ℝ (b.H ω) y))
        ∞ (volume.restrict (cube 0 b.m)) ≤ gauge b ω := by
    unfold gauge derivativeSize forcingHolderGauge
    rw [inv_one, ENNReal.ofReal_one, one_mul]
    exact le_trans (mul_le_mul' le_rfl (eLpNorm_mono_measure _
      (Measure.restrict_mono hsub le_rfl))) (le_add_of_nonneg_right zero_le)
  calc
    _ ≤ ‖b.newFlux ζ b.dv ω - v‖ₑ + ‖v‖ₑ := by
      exact le_trans (le_of_eq (congrArg (‖·‖ₑ) (sub_add_cancel _ v).symm)) (enorm_add_le _ _)
    _ ≤ ENNReal.ofReal C * (gauge b ω * initial b β ω) +
        supValue b ω * (ENNReal.ofReal C * initial b β ω) := by
      refine add_le_add ?_ ((matrix_bound _ _).trans (mul_le_mul' (origin_le b ω)
        (hg.trans (mul_le_mul' le_rfl hn))))
      rw [ENNReal.ofReal_mul hC.le, mul_assoc, mul_assoc] at he
      exact he.trans (mul_le_mul' le_rfl (by rw [← mul_assoc]; exact mul_le_mul' hd hn))
    _ = _ := by rw [mul_left_comm (supValue b ω), ← mul_add, ← add_mul]

/-- The order 32 input controls the new load and the two terms obtained
by freezing the skew field at the origin. -/
theorem skew_estimates (skew : smoothSkewStmt) (d : ℕ) (hd : 2 ≤ d) (ζ : Vec d → ℝ)
    (hζ : IsKernel ζ) : ∃ C : ℝ, 0 < C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ cstar P}
      (b : Expansion hP) (β : ℝ), 0 ≤ β → β ≤ 1/4 → ∀ ω : ShellSequence d,
      Continuous (b.v ω) → b.v ω 0 = 0 → initial b β ω < ∞ →
      ∀ v : H1Function (b.Q 5), v.toFun = b.v ω → v.grad = b.dv ω →
      load b β ω ≤ ENNReal.ofReal (C * 3 ^ 5) * (gauge b ω * initial b β ω) ∧
      ‖b.newFlux ζ b.dv ω‖ₑ ≤ ENNReal.ofReal C * ((gauge b ω + supValue b ω) * initial b β ω) := by
  obtain ⟨C,hC,H⟩ := skew d hd ζ hζ
  refine ⟨C,hC,?_⟩
  intro γ cstar P hP b β hb hb' ω hc h0 hi v hv hdv
  have hn : pairingHolderSeminormOn (b.Q 5) (1-β) (b.v ω) < ∞ := by
    have hh := (seminorm_le b β ω (Set.Subset.refl _)).trans_lt hi
    by_contra! h
    rw [seminorm, top_le_iff.mp h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr
      (by positivity))] at hh
    exact lt_irrefl _ hh
  have hcl := (LocalBlock.localBlock_holderSeminorm_closure _ (by linarith) _
    hc.continuousOn hn).trans_lt hn
  have hmem : (0 : Vec d) ∈ closure (b.Q 5) := by
    apply subset_closure
    rw [Expansion.Q, cube, Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have h := H b.m 5 0 β hb hb' (b.H ω) (increment_smooth b ω) (increment_skew b ω)
  simp only [Nat.cast_ofNat] at h
  constructor
  · rw [load_identity b β ω h0, ← mul_assoc]
    exact (h.1 _ hcl 0 hmem).trans (mul_le_mul' le_rfl (seminorm_le b β ω (Set.Subset.refl _)))
  · have hh := h.2 v (by rw [hv]; exact hcl) 0 (cube_mono (by omega))
    rw [hdv, hv] at hh
    exact commutator_bound b hC ω hh.1 hh.2

end SpontaneousStochasticity.BlockExpansion.Smoothed
