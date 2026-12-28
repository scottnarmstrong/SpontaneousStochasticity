module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
import SpontaneousStochasticity.Energyform.WeakCompactness
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounded convergence on the fixed region of the local weak equation -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Filter Homogenization MeasureTheory TopologicalSpace Set
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} {G : Set (Vec d)}

private theorem real_L2_norm_sq (u : ScalarL2 G) :
    ‖u‖ ^ 2 = ∫ x in G, |u x| ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [Real.inner_apply]
    rw [sq_abs, pow_two]

/-- Dominated convergence on a finite-volume region implies strong L² convergence
when the potentials have a common pointwise bound. -/
theorem local_L2_tendsto [IsFiniteMeasure (volume.restrict G)]
    (u : ScalarL2 G) (w : ℕ → ScalarL2 G) (B : ℝ)
    (hu : ∀ᵐ x ∂volume.restrict G, |u x| ≤ B)
    (hw : ∀ n, ∀ᵐ x ∂volume.restrict G, |w n x| ≤ B)
    (h : ∀ᵐ x ∂volume.restrict G, Tendsto (fun n => w n x) atTop (𝓝 (u x))) :
    Tendsto w atTop (𝓝 u) := by
  have ht : Tendsto (fun n => ∫ x in G, |(w n-u) x| ^ 2) atTop (𝓝 0) := by
    have hzero : (∫ x in G, (0 : ℝ)) = 0 := integral_zero (Vec d) ℝ
    rw [← hzero]
    apply tendsto_integral_of_dominated_convergence (fun _ => (2 * B) ^ 2)
    · intro n
      exact ((Lp.memLp (w n-u)).norm.integrable_sq).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [hu, hw n, Lp.coeFn_sub (w n) u] with x hx hy hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hz]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) _
    · have hsub := ae_all_iff.mpr fun n => Lp.coeFn_sub (w n) u
      filter_upwards [h, hsub] with x hx hxe
      have hh := ((hx.sub (tendsto_const_nhds (x := u x))).abs.pow 2)
      simpa only [hxe, Pi.sub_apply, sub_self, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  have hn := ht.sqrt
  simp only [← real_L2_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] at hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

/-- A common bounded representative gives a common local L² radius. -/
theorem local_L2_bound (u : ScalarL2 G) (B : ℝ)
    [IsFiniteMeasure (volume.restrict G)]
    (h : ∀ᵐ x ∂volume.restrict G, |u x| ≤ B) :
    ‖u‖ ≤ (eLpNorm (fun _ : Vec d => B) 2 (volume.restrict G)).toReal := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (memLp_const B).eLpNorm_ne_top
    (eLpNorm_mono_ae (Lp.memLp u).aestronglyMeasurable (h.mono fun x hx => hx.trans (le_abs_self B)))

open DivergenceFormProcess.Form Resolvent Energyform

/-- At fixed viscosity the restricted solutions converge weakly along a
subsequence. Strong convergence of their values identifies the potential. -/
theorem exhaustion_limit [NeZero d] {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (s : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ)) (hG : IsOpenBoundedConvexDomain G)
    (w : ℕ → H1Function G) (f z : ScalarL2 G)
    (hw : ∀ n, IsScalarForcedWeakSolution
      (fun x => ν.1 • (1 : Mat d) + anchoredStream hg s x) G
      (fun x => f x - w n x) (w n))
    (hz : Tendsto (fun n => (w n).toScalarL2) atTop (𝓝 z))
    (C D : ℝ) (hc : ∀ n, ‖(w n).toScalarL2‖ ≤ C)
    (hd : ∀ n, 2 * ν.1 * ‖(w n).gradToHilbertVectorL2‖ ^ 2 ≤ D) :
    ∃ v : H1Function G, v.toScalarL2 = z ∧
      IsScalarForcedWeakSolution (fun x => ν.1 • (1 : Mat d) + anchoredStream hg s x)
        G (fun x => f x - v x) v ∧
      2 * ν.1 * ‖v.gradToHilbertVectorL2‖ ^ 2 ≤ D := by
  let R := Real.sqrt (D / (2 * ν.1))
  have hr (n : ℕ) : ‖(w n).gradToHilbertVectorL2‖ ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by exact mul_pos two_pos ν.2), mul_comm]
    exact hd n
  obtain ⟨v, σ, hσ, ht⟩ := exists_energyform_h1_weakSubsequence w C R hc hr
  have hv : v.toScalarL2 = z := by
    let L := (innerSL ℝ (v.toScalarL2 - z)).comp
      (ContinuousLinearMap.fst ℝ (ScalarL2 G) (HilbertVectorL2 G))
    have h : inner ℝ (v.toScalarL2 - z) v.toScalarL2 = inner ℝ (v.toScalarL2 - z) z :=
      tendsto_nhds_unique (ht L) (((innerSL ℝ (v.toScalarL2 - z)).continuous.tendsto z).comp
        (hz.comp hσ.tendsto_atTop))
    rw [← sub_eq_zero, ← inner_sub_right, real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  have hgrad (T : HilbertVectorL2 G) :=
    ht ((innerSL ℝ T).comp (ContinuousLinearMap.snd ℝ (ScalarL2 G) (HilbertVectorL2 G)))
  refine ⟨v, hv, ⟨(Lp.memLp f).sub v.memL2, fun φ => ?_⟩, ?_⟩
  · let k := anchoredStream hg s
    let a := fun x => ν.1 • (1 : Mat d) + k x
    have hk := killed_anchoredStream_skew hg s
    have hneg (x : Vec d) : matTranspose ((-k) x) = -(-k) x := by
      change Matrix.transpose (-k x) = - -k x
      rw [Matrix.transpose_neg, ← matTranspose, hk]
    obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hG ν.2 hneg
      (killed_anchoredStream_continuous hg s).neg.continuousOn
    have hT : MemVectorL2 G (fun x => matVecMul (matTranspose (a x)) (φ.toH1Function.grad x)) := by
      have he (x : Vec d) : matTranspose (a x) = ν.1 • (1 : Mat d) + (-k) x := by
        change Matrix.transpose (_ + k x) = _
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, ← matTranspose, hk]
        rfl
      simp_rw [he]
      exact memVectorL2_matVecMul_of_isEllipticFieldOn hEll φ.toH1Function.grad_memVectorL2
    let T := toHilbertVectorL2OfVecField hT
    let L := (innerSL ℝ φ.toH1Function.toScalarL2).comp
      (ContinuousLinearMap.fst ℝ (ScalarL2 G) (HilbertVectorL2 G))
    have he (u : H1Function G) :
        inner ℝ T u.gradToHilbertVectorL2 =
          ∫ x in G, vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x) := by
      change inner ℝ T (toHilbertVectorL2OfVecField u.grad_memVectorL2) = _
      rw [real_inner_comm, inner_toHilbertVectorL2OfVecField_eq_integral]
      exact integral_congr_ae (.of_forall fun x => vecDot_matVecMul_transpose _ _ _)
    have he' (u : H1Function G) :
        inner ℝ φ.toH1Function.toScalarL2 f - L (u.toScalarL2, u.gradToHilbertVectorL2) =
          ∫ x in G, (f x - u x) * φ.toH1Function x := by
      change inner ℝ _ f - inner ℝ φ.toH1Function.toScalarL2 u.toScalarL2 = _
      rw [← inner_sub_right, real_inner_comm, scalarInner_eq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub f u.toScalarL2, u.coeFn_toScalarL2,
        φ.toH1Function.coeFn_toScalarL2] with x hx hy hz
      rw [hx, Pi.sub_apply, hy, hz]
    rw [← he, ← he']
    apply tendsto_nhds_unique (hgrad T)
    apply (tendsto_const_nhds.sub (ht L)).congr
    intro n
    exact ((he' (w (σ n))).trans ((hw (σ n)).2 φ).symm).trans (he _).symm
  · let V := v.gradToHilbertVectorL2
    have hl : inner ℝ V V ≤ ‖V‖ * R :=
      le_of_tendsto' (hgrad V) fun n => (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hr (σ n)) (norm_nonneg _))
    rw [real_inner_self_eq_norm_sq, sq] at hl
    have hR : ‖V‖ ≤ R := by
      rcases (norm_nonneg V).eq_or_lt with h|h
      · exact h.symm.trans_le (Real.sqrt_nonneg _)
      exact le_of_mul_le_mul_left hl h
    rw [mul_comm, ← le_div_iff₀ (mul_pos two_pos ν.2)]
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans
      ((le_div_iff₀ (mul_pos two_pos ν.2)).mpr (by rw [mul_comm]; exact hd 0)))).mp hR

end

end SpontaneousStochasticity.Deductions.FellerEndpoint
