module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Moments
public import SpontaneousStochasticity.Pairing.Basic
import SpontaneousStochasticity.BlockExpansion.Conditioning.Norm
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.LocalBlock.HolderClosure

/-! # Measurability and estimates for continuous fields -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Conditioning

open MeasureTheory Homogenization Pairing Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open TopologicalSpace

variable {A T V : Type*} [MeasurableSpace A] {μ : Measure A}
  [TopologicalSpace T] [SecondCountableTopology T]
  [NormedAddCommGroup V]

theorem sup_meas {f : A → T → ℝ≥0∞}
    (hm : ∀ t, Measurable fun a => f a t)
    (hc : ∀ᵐ a ∂μ, Continuous (f a)) :
    AEMeasurable (fun a => ⨆ t, f a t) μ := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable s := hs.to_subtype
  refine (Measurable.iSup (fun t : s => hm t)).aemeasurable.congr ?_
  filter_upwards [hc] with a ha
  refine le_antisymm (iSup_le fun t => le_iSup (f a) t) (iSup_le fun t => ?_)
  exact hd.denseRange_val.induction_on t (isClosed_le ha continuous_const)
    (fun t => le_iSup (fun u : s => f a u) t)

variable {U : Set (Vec d)} {f : A → Vec d → V}

@[expose] noncomputable def supN (U : Set (Vec d)) (g : Vec d → V) : ℝ≥0∞ :=
  ⨆ x ∈ closure U, ‖g x‖ₑ

theorem supN_meas (hm : ∀ x, StronglyMeasurable fun a => f a x)
    (hc : ∀ᵐ a ∂μ, ContinuousOn (f a) (closure U)) :
    AEMeasurable (fun a => supN U (f a)) μ := by
  simp only [supN, iSup_subtype']
  exact sup_meas (fun x => (hm x.val).enorm)
    (hc.mono fun _ h => (continuousOn_iff_continuous_domRestrict.mp h).enorm)

/-- A countable dense set of distinct pairs computes the seminorm of a continuous field. -/
theorem holder_meas (α : ℝ) (hm : ∀ x, StronglyMeasurable fun a => f a x)
    (hc : ∀ᵐ a ∂μ, ContinuousOn (f a) U) :
    AEMeasurable (fun a => pairingHolderSeminormOn U α (f a)) μ := by
  let T := {p : U × U // p.1.val ≠ p.2.val}
  let l := fun t : T => t.val.1.val
  let r := fun t : T => t.val.2.val
  let g := fun a t => ENNReal.ofReal (‖f a (l t) - f a (r t)‖ / euclideanDist (l t) (r t) ^ α)
  have e (a) : pairingHolderSeminormOn U α (f a) = ⨆ t, g a t := by
    refine le_antisymm (iSup_le fun x => iSup_le fun hx => iSup_le fun y =>
      iSup_le fun hy => iSup_le fun h => le_iSup (g a) ⟨(⟨x, hx⟩,⟨y, hy⟩), h⟩) ?_
    exact iSup_le fun t => le_iSup_of_le (l t) (le_iSup_of_le t.val.1.property
      (le_iSup_of_le (r t) (le_iSup_of_le t.val.2.property (le_iSup_of_le t.property le_rfl))))
  simp_rw [e]
  apply sup_meas
  · intro t
    exact (((hm _).sub (hm _)).norm.measurable.div_const _).ennreal_ofReal
  filter_upwards [hc] with a ha
  have h := continuousOn_iff_continuous_domRestrict.mp ha
  have hl : Continuous (fun t => f a (l t)) := h.comp (continuous_fst.comp continuous_subtype_val)
  have hr : Continuous (fun t => f a (r t)) := h.comp (continuous_snd.comp continuous_subtype_val)
  have hd (t : T) : euclideanDist (l t) (r t) ≠ 0 := by
    rw [euclideanDist_eq_norm_sub_ofVec, norm_ne_zero_iff, sub_ne_zero]
    exact (HilbertVec.continuousLinearEquivVec d).symm.injective.ne t.property
  have hdist : Continuous (fun t => euclideanDist (l t) (r t)) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    have hv := (HilbertVec.continuousLinearEquivVec d).symm.continuous
    exact ((hv.comp (show Continuous l by unfold l; fun_prop)).sub
      (hv.comp (show Continuous r by unfold r; fun_prop))).norm
  exact ENNReal.continuous_ofReal.comp ((hl.sub hr).norm.div (hdist.rpow_const (p := α) (fun t => Or.inl (hd t)))
    (fun t => (Real.rpow_pos_of_pos (lt_of_le_of_ne (euclideanDist_nonneg _ _) (hd t).symm) _).ne'))

theorem cube_compact (m : ℤ) : IsCompact (closure (cube (0 : Vec d) m)) := by
  rw [cube, Classical.closure_openCube_eq_supClosedBall _ (by positivity)]
  exact isCompact_closedBall _ _

theorem cube_vol (m : ℤ) : volume (cube (0 : Vec d) m) ≠ 0 ∧ volume (cube (0 : Vec d) m) ≠ ∞ := by
  rw [cube, Classical.volume_openCube_side _ (by positivity)]
  exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.ofReal_ne_top⟩

theorem cube_zero (m : ℤ) : (0 : Vec d) ∈ cube 0 m := by
  rw [cube, Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.mem_ball_self (by positivity)

theorem cube_open (m : ℤ) : IsOpen (cube (0 : Vec d) m) := by
  rw [cube, Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.isOpen_ball

theorem cube_mono {m n : ℤ} (h : m ≤ n) : cube (0 : Vec d) m ⊆ cube 0 n := by
  rw [cube, cube, Classical.openCube_eq_supBall _ (by positivity),
    Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) h) (by norm_num))

theorem quotient_le {α : ℝ} {g : Vec d → V} {x y : Vec d}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ENNReal.ofReal (‖g x - g y‖ / euclideanDist x y ^ α) ≤ pairingHolderSeminormOn U α g :=
  le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
    (le_iSup_of_le hxy le_rfl))))

theorem pinned_bound (hU : IsCompact (closure U)) (h0 : 0 ∈ U) {α : ℝ} (ha : 0 < α) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ g : Vec d → V, ContinuousOn g (closure U) → g 0 = 0 →
      pairingHolderSeminormOn U α g < ∞ →
      supN U g ≤ c * pairingHolderSeminormOn U α g := by
  have hd : Continuous (fun x : Vec d => euclideanDist x 0 ^ α) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact (((HilbertVec.continuousLinearEquivVec d).symm.continuous.sub
      continuous_const).norm.rpow_const (fun _ => Or.inr ha.le))
  obtain ⟨C, hC⟩ := hU.bddAbove_image hd.continuousOn
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun g hg hz hf => ?_⟩
  refine iSup_le fun x => iSup_le fun hx => ?_
  by_cases he : x = 0
  · simp [he, hz]
  have hp : 0 < euclideanDist x 0 ^ α := by
    rw [euclideanDist_eq_norm_sub_ofVec]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
      ((HilbertVec.continuousLinearEquivVec d).symm.injective.ne he))) _
  have hh : ENNReal.ofReal (‖g x - g 0‖ / euclideanDist x 0 ^ α) ≤
      pairingHolderSeminormOn U α g :=
    le_trans (quotient_le hx (subset_closure h0) he)
      (LocalBlock.localBlock_holderSeminorm_closure α ha g hg hf)
  rw [hz, sub_zero, ENNReal.ofReal_le_iff_le_toReal hf.ne, div_le_iff₀ hp] at hh
  rw [← ofReal_norm, mul_comm, ← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_mul
    ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (hh.trans (mul_le_mul_of_nonneg_left
    (hC (Set.mem_image_of_mem _ hx)) ENNReal.toReal_nonneg))

/-- Pinning at zero upgrades square integrability of the seminorm to that of the uniform norm. -/
theorem sup_mem (hU : IsCompact (closure U)) (h0 : 0 ∈ U)
    {α : ℝ} (ha : 0 < α) (hm : ∀ x, StronglyMeasurable fun a => f a x)
    (hc : ∀ᵐ a ∂μ, ContinuousOn (f a) (closure U) ∧ f a 0 = 0)
    {X : A → ℝ≥0∞} (hX : MemLp X 2 μ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞)
    (hb : ∀ᵐ a ∂μ, c * pairingHolderSeminormOn U α (f a) ≤ X a) :
    MemLp (fun a => supN U (f a)) 2 μ := by
  obtain ⟨C, hC, H⟩ := pinned_bound (V := V) hU h0 ha
  have hme := (supN_meas hm (hc.mono fun _ h => h.1)).aestronglyMeasurable
  apply memLp_iff.mpr
  refine lt_of_le_of_lt (scale_bound hme (c := C * c⁻¹) (g := X) ?_)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top (ENNReal.inv_ne_top.mpr hc0).lt_top)
      hX.eLpNorm_lt_top)
  filter_upwards [hc, hb, finite_ae hX.eLpNorm_lt_top] with a h b t
  have h' := mul_le_mul_right b c⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at h'
  rw [enorm_eq_self, mul_assoc]
  exact (H _ h.1 h.2 (h'.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hc0).lt_top t))).trans
    (mul_le_mul_right h' _)

variable [NormedSpace ℝ V]

theorem mean_cont [IsProbabilityMeasure μ] (hm : ∀ x, StronglyMeasurable fun a => f a x)
    (hc : ∀ᵐ a ∂μ, ContinuousOn (f a) (closure U))
    (hs : MemLp (fun a => supN U (f a)) 2 μ) :
    ContinuousOn (fun x => ∫ a, f a x ∂μ) (closure U) ∧
    ∀ x ∈ closure U, MemLp (fun a => f a x) 2 μ := by
  have h (x) (hx : x ∈ closure U) :
      ∀ᵐ a ∂μ, ‖f a x‖ ≤ (supN U (f a)).toReal := by
    filter_upwards [finite_ae hs.eLpNorm_lt_top] with a ha
    apply (ENNReal.ofReal_le_iff_le_toReal ha.ne).mp
    rw [ofReal_norm]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  have hr := memLp_iff.mpr ((real_norm hs.aestronglyMeasurable 2).trans_lt hs.eLpNorm_lt_top)
  refine ⟨continuousOn_of_dominated (fun x _ => (hm x).aestronglyMeasurable)
    h (hr.integrable (by norm_num)) hc, fun x hx => ?_⟩
  exact hr.mono (hm x).aestronglyMeasurable ((h x hx).mono fun _ he => he.trans (Real.le_norm_self _))

/-- Each difference quotient of the average satisfies the same root mean square bound. -/
theorem holder_mean [IsProbabilityMeasure μ] {α c : ℝ} (hc : 0 ≤ c)
    {X : A → ℝ≥0∞}
    (hi : ∀ x ∈ U, Integrable (fun a => f a x) μ)
    (hb : ∀ᵐ a ∂μ, ENNReal.ofReal c * pairingHolderSeminormOn U α (f a) ≤ X a) :
    ENNReal.ofReal c * pairingHolderSeminormOn U α (fun x => ∫ a, f a x ∂μ) ≤
      eLpNorm X 2 μ := by
  simp only [pairingHolderSeminormOn, ENNReal.mul_iSup]
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => iSup_le fun hxy => ?_
  let k := c / euclideanDist x y ^ α
  have hk : 0 ≤ k := div_nonneg hc (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have he (v : V) : ENNReal.ofReal c * ENNReal.ofReal (‖v‖ / euclideanDist x y ^ α) =
      ‖k • v‖ₑ := by
    rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg hk, ← ENNReal.ofReal_mul hc]
    congr 1
    unfold k
    ring
  rw [he, ← integral_sub (hi x hx) (hi y hy), ← integral_smul]
  refine (enorm_mean _).trans (eLpNorm_mono_enorm_ae
    (((hi x hx).1.sub (hi y hy).1).const_smul k) ?_)
  filter_upwards [hb] with a ha
  rw [enorm_eq_self, ← he]
  exact le_trans (mul_le_mul_right (quotient_le hx hy hxy) _) ha

end SpontaneousStochasticity.BlockExpansion.Conditioning
