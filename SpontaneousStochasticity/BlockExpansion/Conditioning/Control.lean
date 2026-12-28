module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
public import SpontaneousStochasticity.BlockExpansion.Conditioning.Fields
import SpontaneousStochasticity.BlockExpansion.Conditioning.Load
import SpontaneousStochasticity.BlockExpansion.Conditioning.Norm
import SpontaneousStochasticity.LocalBlock.HolderClosure

/-! # From local size estimates to uniform and load bounds -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP) {β : ℝ} {i : ℤ}
  {f : ShellSequence d → Vec d → ℝ} {g F : ShellSequence d → Vec d → Vec d}

@[expose] noncomputable def potWeight (m : ℤ) (β : ℝ) :=
  ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ)))

theorem pot_le (ω : ShellSequence d) :
    potWeight b.m β * pairingHolderSeminormOn (b.Q i) (1 - β) (f ω) ≤
      b.Y β i f g F ω :=
  by
    unfold Expansion.Y localSize holderPairNorm
    exact le_trans le_self_add le_add_self

theorem regular_Y (ha : 0 < 1 - β) (hm : Measurable (Function.uncurry f))
    (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (f ω) ∧ f ω 0 = 0)
    (hy : MemLp (b.Y β i f g F) 2 P.toMeasure) :
    Regular P (b.Q i) f := by
  refine ⟨hm, hc.mono (fun _ h => h.1.continuousOn), ?_⟩
  exact sup_mem (cube_compact _) (cube_zero _) ha (section_meas hm)
    (hc.mono fun _ h => ⟨h.1.continuousOn, h.2⟩) hy
    (c := potWeight b.m β) (by unfold potWeight; positivity) ENNReal.ofReal_ne_top
    (Filter.Eventually.of_forall (pot_le b))

theorem Y_finite (ha : 0 < 1 - β)
    (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (f ω) ∧ f ω 0 = 0)
    (hy : MemLp (b.Y β i f g F) 2 P.toMeasure) :
    ∀ᵐ ω ∂P.toMeasure, pairingHolderSeminormOn (closure (b.Q i)) (1 - β) (f ω) < ∞ := by
  filter_upwards [hc, finite_ae hy.eLpNorm_lt_top] with ω h t
  have ht := (pot_le b ω).trans_lt t
  have hf : pairingHolderSeminormOn (b.Q i) (1 - β) (f ω) < ∞ := by
    by_contra! h'
    rw [top_unique h', ENNReal.mul_top (by unfold potWeight; positivity)] at ht
    exact lt_irrefl _ ht
  exact (LocalBlock.localBlock_holderSeminorm_closure _ ha _ h.1.continuousOn hf).trans_lt hf

theorem promote_meas (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun ω => HilbertVec.ofVec ∘ F ω) :=
  (HilbertVec.ofVecL d).continuous.measurable.comp hm

theorem loadSize_meas (m : ℤ) (β s : ℝ) (U : Set (Vec d))
    (hm : Measurable (Function.uncurry F))
    (hc : ∀ᵐ ω ∂P.toMeasure, ContinuousOn (F ω) U) :
    AEStronglyMeasurable (fun ω => loadSize m β s U (F ω)) P.toMeasure := by
  apply AEMeasurable.aestronglyMeasurable
  exact aemeasurable_const.mul (holder_meas _ (section_meas (promote_meas hm))
    (hc.mono fun _ h => (HilbertVec.ofVecL d).continuous.comp_continuousOn h))

theorem regular_load (ha : 0 < 1 - β)
    (hm : Measurable (Function.uncurry F))
    (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (F ω) ∧ F ω 0 = 0)
    (hy : MemLp (fun ω => loadSize b.m β b.s (b.Q i) (F ω)) 2 P.toMeasure) :
    Regular P (b.Q i) F ∧ MemLp (fun ω => supN (b.Q i) (HilbertVec.ofVec ∘ F ω)) 2
      P.toMeasure := by
  have hs : 0 < b.s := (effectiveDiffusivity P hP b.m b.ν).property
  have hC := hc.mono fun _ h => h.1.continuousOn (s := closure (b.Q i))
  have hB : MemLp (fun ω => supN (b.Q i) (HilbertVec.ofVec ∘ F ω)) 2 P.toMeasure := by
    refine sup_mem (cube_compact _) (cube_zero _) ha (section_meas (promote_meas hm)) ?_ hy
      (c := ENNReal.ofReal (b.s⁻¹ * (3 : ℝ) ^ ((1 - β) * (b.m : ℝ)))) (by positivity)
      ENNReal.ofReal_ne_top (Filter.Eventually.of_forall fun _ => le_rfl)
    filter_upwards [hc] with ω h
    exact ⟨(HilbertVec.ofVecL d).continuous.comp_continuousOn h.1.continuousOn,
      by rw [Function.comp_apply, h.2]; exact map_zero (HilbertVec.ofVecL d)⟩
  refine ⟨⟨hm, hC, memLp_iff.mpr (lt_of_le_of_lt (eLpNorm_mono_enorm_ae
    (supN_meas (section_meas hm) hC).aestronglyMeasurable ?_) hB.eLpNorm_lt_top)⟩, hB⟩
  filter_upwards with ω
  simp only [enorm_eq_self, supN, Function.comp_apply, ← ofReal_norm]
  exact iSup_mono fun x => iSup_mono fun _ =>
    ENNReal.ofReal_le_ofReal (HilbertVec.norm_le_norm_ofVec _)

noncomputable abbrev gauge (k : ℕ) :=
  derivativeSize hP b.ν b.m b.h (b.Q k)

/-- The fixed-scale product estimate for a pinned potential. -/
@[expose] def ProductEstimate (β C : ℝ) (k : ℕ) : Prop :=
  ∀ (f : ShellSequence d → Vec d → ℝ) (ω : ShellSequence d), f ω 0 = 0 →
    pairingHolderSeminormOn (closure (b.Q k)) (1 - β) (f ω) < ∞ →
    loadSize b.m β b.s (b.Q k) (b.load f ω) ≤
      ENNReal.ofReal (C * 3 ^ k) * gauge b k ω *
        (potWeight b.m β * pairingHolderSeminormOn (b.Q k) (1 - β) (f ω))

/-- Hölder’s inequality combines the derivative bound of order 48 with the potential
bound of order 16 to give the load bound of order 12. -/
theorem load_bound {k : ℕ} {C : ℝ}
    (he : ProductEstimate b β C k) (ha : 0 < 1 - β)
    (hm : Measurable (Function.uncurry f))
    (hc : ∀ᵐ ω ∂P.toMeasure, Continuous (f ω) ∧ f ω 0 = 0)
    (hg : MemLp (gauge b k) 48 P.toMeasure)
    (hy : MemLp (b.Y β k f g F) 16 P.toMeasure) :
    eLpNorm (fun ω => loadSize b.m β b.s (b.Q k) (b.load f ω)) 12 P.toMeasure ≤
      ENNReal.ofReal (C * 3 ^ k) *
        (eLpNorm (gauge b k) 48 P.toMeasure * eLpNorm (b.Y β k f g F) 16 P.toMeasure) := by
  let : ENNReal.HolderTriple 48 16 12 := by
    have h : (48 : ℝ).HolderTriple 16 12 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  have hme := loadSize_meas b.m β b.s (b.Q k) (load_meas b hm)
    (hc.mono fun _ h => (load_cont b h.1).continuousOn)
  refine le_trans (scale_bound hme ?_) (mul_le_mul_right
    (product_bound (by norm_num) (by norm_num) hg hy) _)
  filter_upwards [hc, Y_finite b ha hc (hy.mono_exponent (by norm_num))] with ω h ht
  rw [enorm_eq_self, ← mul_assoc]
  exact (he f ω h.2 ht).trans (mul_le_mul_right (pot_le b ω) _)

theorem load_reg_old {C : ℝ} (he : ProductEstimate b β C 5) (ha : 0 < 1 - β)
    (hg : MemLp (gauge b 5) 48 P.toMeasure)
    (hy : MemLp (b.Y β 5 b.u b.du 0) 16 P.toMeasure) :
    Regular P (b.Q 5) (b.load b.u) := by
  have hc := b.old.2.2.mono fun _ h => And.intro h.1 h.2.1
  have ht := (load_bound b he ha b.old.1 hc hg hy).trans_lt (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hg.eLpNorm_lt_top hy.eLpNorm_lt_top))
  refine (regular_load b ha (load_meas b b.old.1) ?_
    ((memLp_iff.mpr ht).mono_exponent (by norm_num))).1
  filter_upwards [hc] with ω h
  exact ⟨load_cont b h.1, by simp [Expansion.load, h.2]⟩

end SpontaneousStochasticity.BlockExpansion.Conditioning
