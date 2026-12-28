module

public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
import SpontaneousStochasticity.Strongrate.SampleBounds
import SpontaneousStochasticity.Closed.BoundedIterate

/-! # Simultaneous bounds on scalar classes in L² and L∞ -/

public section

namespace SpontaneousStochasticity.UniformRates.Transport

open Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)}

/-- Both norm estimates on the scalar class. The second uses arbitrary
positive bounds on the data, so it applies directly to compositions. -/
structure Bounds (T : ScalarL2 Q →L[ℝ] ScalarL2 Q) (K : ℝ) : Prop where
  pos : 0 < K
  l2 : ∀ f, ‖T f‖ ≤ K * ‖f‖
  top : ∀ (f : ScalarL2 Q) (D : ℝ), 0 < D →
    (∀ᵐ x ∂volume.restrict Q, |f x| ≤ D) →
    ∀ᵐ x ∂volume.restrict Q, |T f x| ≤ K * D

namespace Bounds

variable {T S : ScalarL2 Q →L[ℝ] ScalarL2 Q} {K L : ℝ}

theorem mono (hT : Bounds T K) (h : K ≤ L) : Bounds T L where
  pos := hT.pos.trans_le h
  l2 f := (hT.l2 f).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  top f D hD hf := (hT.top f D hD hf).mono fun _ hx =>
    hx.trans (mul_le_mul_of_nonneg_right h hD.le)

theorem comp (hT : Bounds T K) (hS : Bounds S L) : Bounds (T.comp S) (K * L) where
  pos := mul_pos hT.pos hS.pos
  l2 f := by
    rw [mul_assoc]
    exact (hT.l2 _).trans (mul_le_mul_of_nonneg_left (hS.l2 f) hT.pos.le)
  top f D hD hf := by
    rw [mul_assoc]
    exact hT.top _ _ (mul_pos hS.pos hD) (hS.top f D hD hf)

theorem sub (hT : Bounds T K) (hS : Bounds S L) : Bounds (T - S) (K + L) where
  pos := add_pos hT.pos hS.pos
  l2 f := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hT.l2 f) (hS.l2 f))
  top f D hD hf := by
    rw [add_mul, sub_apply]
    filter_upwards [hT.top f D hD hf, hS.top f D hD hf, Lp.coeFn_sub (T f) (S f)]
      with x ht hs he
    rw [he, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add ht hs)

/-- Adding a scalar multiple of a bounded operator to the identity. -/
theorem shift (hT : Bounds T K) (a : ℝ) :
    Bounds (ContinuousLinearMap.id ℝ _ + a • T) (1 + |a| * K) where
  pos := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (abs_nonneg _) hT.pos.le)
  l2 f := by
    change ‖f + a • T f‖ ≤ _
    rw [add_mul, one_mul, mul_assoc]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hT.l2 f) (abs_nonneg _)
  top f D hD hf := by
    change ∀ᵐ x ∂volume.restrict Q, |(f + a • T f) x| ≤ _
    rw [add_mul, one_mul, mul_assoc]
    filter_upwards [hf, hT.top f D hD hf, Lp.coeFn_add f (a • T f), Lp.coeFn_smul a (T f)]
      with x hx ht he ha
    rw [he, Pi.add_apply, ha, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le ..).trans (add_le_add hx ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

private theorem normalize (f : ScalarL2 Q) {D : ℝ} (hD : 0 < D)
    (hf : ∀ᵐ x ∂volume.restrict Q, |f x| ≤ D) :
    ∃ g : UnitLoad Q, f = D • g.1.1 := by
  let g := D⁻¹ • f
  have hb : ∀ᵐ x ∂volume.restrict Q, ‖g x‖ ≤ 1 := by
    filter_upwards [hf, Lp.coeFn_smul D⁻¹ f] with x hx he
    change ‖(D⁻¹ • f) x‖ ≤ _
    rw [he, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD),
      Real.norm_eq_abs, inv_mul_le_iff₀ hD, mul_one]
    exact hx
  have hm := Lp.aestronglyMeasurable g
  have hg : eLpNorm g ∞ (volume.restrict Q) ≤ 1 := by
    rw [eLpNorm_exponent_top hm, ← ENNReal.ofReal_one]
    exact eLpNormEssSup_le_of_ae_bound hb
  exact ⟨⟨⟨g, memLp_top_of_bound hm 1 hb⟩, hg⟩, (smul_inv_smul₀ hD.ne' f).symm⟩

/-- It suffices to estimate each operator on its unit ball. -/
theorem of_unit (hK : 0 < K)
    (h₂ : ∀ f : ScalarL2 Q, ‖f‖ ≤ 1 → ‖T f‖ ≤ K)
    (htop : ∀ f : UnitLoad Q, ∀ᵐ x ∂volume.restrict Q, |T f.1.1 x| ≤ K) :
    Bounds T K where
  pos := hK
  l2 f := by
    by_cases hf : f = 0
    · simp [hf]
    have hn := norm_pos_iff.mpr hf
    have h := h₂ (‖f‖⁻¹ • f) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_le_iff₀ hn, mul_comm] at h
    exact h
  top f D hD hf := by
    obtain ⟨g, rfl⟩ := normalize f hD hf
    rw [map_smul, mul_comm K]
    filter_upwards [htop g, Lp.coeFn_smul D (T g.1.1)] with x hx he
    rw [he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left hx hD.le

end Bounds

variable [NeZero d] {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
  (j : OmegaReg d γ) (z : Vec d) (r : ℝ) (ν lam : Ioi (0 : ℝ))

/-- The linear realization of the positive-discount resolvent. -/
noncomputable def R : ScalarL2 (openCube z r) →L[ℝ] ScalarL2 (openCube z r) :=
  (Strongrate.strongrate_exists_resolvent_operator hg j z r ν lam).choose

theorem R_apply (f : ScalarL2 (openCube z r)) :
    R hg j z r ν lam f = toL2 (killedResolvent hg j z r ν.2 lam.2.le f) :=
  (Strongrate.strongrate_exists_resolvent_operator hg j z r ν lam).choose_spec.2 f

/-- The reciprocal discount bounds both norms of the resolvent. -/
theorem bounds_R : Bounds (R hg j z r ν lam) (lam : ℝ)⁻¹ where
  pos := inv_pos.mpr lam.2
  l2 f := ((R hg j z r ν lam).le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (Strongrate.strongrate_exists_resolvent_operator hg j z r ν lam).choose_spec.1 (norm_nonneg _))
  top f D hD hf := by
    rw [R_apply]
    have hm : MemLp f ∞ (volume.restrict (openCube z r)) :=
      memLp_top_of_bound (Lp.aestronglyMeasurable f) D (by simpa only [Real.norm_eq_abs] using hf)
    exact Closed.closed_boundedResolvent_ae_abs_le hg j z r ν lam ⟨f, hm⟩ hD.le hf

end SpontaneousStochasticity.UniformRates.Transport
