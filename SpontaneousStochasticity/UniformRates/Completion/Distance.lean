module

public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # The two unit balls and the metric on pairs of resolvents -/

public section

namespace SpontaneousStochasticity.UniformRates.Completion

open Homogenization MeasureTheory Resolvent Set
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)}

/-- Inclusion of bounded classes in L² on a domain of finite measure,
realized by multiplication by the constant one in L². -/
noncomputable def inclusion (Q : Set (Vec d)) [IsFiniteMeasure (volume.restrict Q)] :
    Lp ℝ ∞ (volume.restrict Q) →L[ℝ] ScalarL2 Q :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict Q) 2 ∞ 2
    (Lp.const 2 (volume.restrict Q) (1 : ℝ))

section
variable [IsFiniteMeasure (volume.restrict Q)]

theorem inclusion_ae (f : Lp ℝ ∞ (volume.restrict Q)) :
    inclusion Q f =ᵐ[volume.restrict Q] f := by
  let m := volume.restrict Q
  have h : inclusion Q f =ᵐ[m] fun x => Lp.const 2 m (1 : ℝ) x * f x :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (Lp.const 2 m (1 : ℝ)) f
  filter_upwards [h, Lp.coeFn_const 2 m (1 : ℝ)] with x hx h1
  exact hx.trans (by rw [h1, Function.const_apply, one_mul])

theorem inclusion_toLp (f : KilledBoundedLoad Q) :
    inclusion Q (f.2.toLp f.1) = f.1 :=
  Lp.ext ((inclusion_ae _).trans f.2.coeFn_toLp)

theorem inclusion_memLp (f : Lp ℝ ∞ (volume.restrict Q)) :
    MemLp (inclusion Q f) ∞ (volume.restrict Q) :=
  (Lp.memLp f).ae_eq (inclusion_ae f).symm

theorem inclusion_norm (f : Lp ℝ ∞ (volume.restrict Q)) :
    eLpNorm (inclusion Q f) ∞ (volume.restrict Q) = ENNReal.ofReal ‖f‖ := by
  rw [eLpNorm_congr_ae (inclusion_ae f), ofReal_norm, Lp.enorm_def]

private theorem unitLoad_of_norm_eq_one (f : Lp ℝ ∞ (volume.restrict Q)) (hf : ‖f‖ = 1) :
    ∃ g : UnitLoad Q, g.1.2.toLp g.1.1 = f := by
  refine ⟨⟨⟨inclusion Q f, inclusion_memLp f⟩, ?_⟩, ?_⟩
  · change eLpNorm (inclusion Q f) ∞ _ ≤ 1
    rw [inclusion_norm, hf, ENNReal.ofReal_one]
  · exact Lp.ext ((inclusion_memLp f).coeFn_toLp.trans (inclusion_ae f))

end

/-- The uniform and Hilbert space realizations, with the maximum metric. -/
abbrev Operators (Q : Set (Vec d)) [CompactSpace (closure Q)] :=
  (Lp ℝ ∞ (volume.restrict Q) →L[ℝ] C(closure Q, ℝ)) × (ScalarL2 Q →L[ℝ] ScalarL2 Q)

variable [CompactSpace (closure Q)] (A B : Operators Q)

/-- Evaluate the uniform operator on a bounded scalar class. -/
@[expose] noncomputable def onLoad (f : KilledBoundedLoad Q) : C(closure Q, ℝ) :=
  A.1 (f.2.toLp f.1)

/-- A bound for the sum of the suprema controls each operator norm. -/
theorem dist_le_of_operatorDistance [IsFiniteMeasure (volume.restrict Q)] {C : ℝ} (hC : 0 ≤ C)
    (h : operatorDistance (onLoad A) (onLoad B) A.2 B.2 ≤ ENNReal.ofReal C) :
    dist A B ≤ C := by
  rw [Prod.dist_eq, dist_eq_norm A.1 B.1, dist_eq_norm A.2 B.2]
  unfold operatorDistance at h
  refine max_le (ContinuousLinearMap.opNorm_le_of_unit_norm hC ?_)
    (ContinuousLinearMap.opNorm_le_of_unit_norm hC ?_)
  · intro f hf
    obtain ⟨g, rfl⟩ := unitLoad_of_norm_eq_one f hf
    apply (ContinuousMap.norm_le _ hC).mpr
    intro x
    rw [Real.norm_eq_abs]
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    refine le_trans ?_ (le_self_add.trans h)
    exact le_iSup_of_le g (le_iSup_of_le x (by rfl))
  · intro f hf
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    refine le_trans ?_ (le_add_self.trans h)
    exact le_iSup_of_le f (le_iSup_of_le hf.le (by rfl))

/-- Conversely each unit ball costs at most the distance in the product space. -/
theorem operatorDistance_le_of_dist {C : ℝ} (hC : 0 ≤ C) (h : dist A B ≤ C) :
    operatorDistance (onLoad A) (onLoad B) A.2 B.2 ≤ ENNReal.ofReal (2 * C) := by
  rw [Prod.dist_eq, max_le_iff, dist_eq_norm A.1 B.1, dist_eq_norm A.2 B.2] at h
  rw [two_mul, ENNReal.ofReal_add hC hC]
  unfold operatorDistance
  apply add_le_add
  · refine iSup_le fun f => iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    let g := f.1.2.toLp f.1.1
    have hg : ‖g‖ ≤ 1 := by
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top f.2).trans_eq ENNReal.toReal_one
    rw [← Real.norm_eq_abs]
    exact (((A.1 - B.1) g).norm_coe_le_norm x).trans
      (((A.1 - B.1).le_opNorm g).trans ((mul_le_of_le_one_right (norm_nonneg _) hg).trans h.1))
  · refine iSup_le fun f => iSup_le fun hf => ENNReal.ofReal_le_ofReal ?_
    exact ((A.2 - B.2).le_opNorm f).trans ((mul_le_of_le_one_right (norm_nonneg _) hf).trans h.2)

end SpontaneousStochasticity.UniformRates.Completion
