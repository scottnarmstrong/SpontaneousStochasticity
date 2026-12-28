module

public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-! # Tensor products of continuous functions vanishing at infinity -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Particles

open Filter Set Topology
open scoped ZeroAtInfty BigOperators

variable {I S : Type*} [Fintype I] [TopologicalSpace S]

private theorem factor_bound (f : C₀(S, ℝ)) (x : S) : ‖f x‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm x

/-- The product of finitely many coordinate functions vanishes at infinity. -/
noncomputable def tensor (f : I → C₀(S, ℝ)) : C₀(I → S, ℝ) where
  toFun x := ∏ i, f i (x i)
  continuous_toFun := continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  zero_at_infty' := by
    classical
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let M := ∏ i, (‖f i‖ + 1)
    have hM : 0 < M := Finset.prod_pos fun i _ => by positivity
    have htail (i : I) : ∀ᶠ z in cocompact S, ‖f i z‖ < ε / M := by
      simpa only [dist_zero_right] using
        Metric.tendsto_nhds.mp (zero_at_infty (f i)) _ (div_pos hε hM)
    choose K hK hsmall using fun i => mem_cocompact.mp (htail i)
    filter_upwards [(isCompact_univ_pi hK).compl_mem_cocompact] with x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ K i := by
      simpa only [mem_compl_iff, mem_univ_pi, not_forall] using hx
    rw [dist_zero_right, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i, ‖f j (x j)‖) ≤ M := by
      calc
        _ ≤ ∏ j ∈ Finset.univ.erase i, (‖f j‖ + 1) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
            linarith [factor_bound (f j) (x j)]
        _ ≤ M := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
          (fun _ _ => by positivity) (fun j _ _ => by linarith [norm_nonneg (f j)])
    calc
      _ ≤ ‖f i (x i)‖ * M := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right (hsmall i hi) hM
      _ = ε := div_mul_cancel₀ _ hM.ne'

@[simp] theorem tensor_apply (f : I → C₀(S, ℝ)) (x : I → S) :
    tensor f x = ∏ i, f i (x i) := rfl

/-- Finite products depend continuously on their factors for the uniform norm. -/
theorem continuous_tensor : Continuous (tensor (I := I) (S := S)) := by
  apply (ZeroAtInftyContinuousMap.isometry_toBCF.isUniformInducing.isInducing.continuous_iff).mpr
  have h (f : I → C₀(S, ℝ)) : (tensor f).toBCF =
      ∏ i, (f i).toBCF.compContinuous ⟨fun x : I → S => x i, continuous_apply i⟩ := by
    ext x
    simp [tensor_apply]
  simp_rw [Function.comp_def, h]
  exact continuous_finsetProd _ fun i _ =>
    (BoundedContinuousFunction.lipschitz_compContinuous _).continuous.comp
      (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp (continuous_apply i))

/-- The linear span of all elementary tensors. -/
noncomputable def tensorSpan : Submodule ℝ C₀(I → S, ℝ) :=
  Submodule.span ℝ (range (tensor (I := I) (S := S)))

theorem tensor_mem_span (f : I → C₀(S, ℝ)) : tensor f ∈ tensorSpan :=
  Submodule.subset_span (mem_range_self f)

private theorem tensorSpan_mul {f g : C₀(I → S, ℝ)}
    (hf : f ∈ tensorSpan) (hg : g ∈ tensorSpan) : f * g ∈ tensorSpan := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    convert tensor_mem_span (fun i => a i * b i) using 1
    ext x
    simp [Finset.prod_mul_distrib]
  | zero_left g hg => simp
  | zero_right f hf => simp
  | add_left f₁ f₂ g _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right f g₁ g₂ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left r f g _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r f g _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

variable [T3Space S] [LocallyCompactSpace S]

omit [Fintype I] in
private theorem exists_tensor_one (x : I → S) : ∃ f : I → C₀(S, ℝ), ∀ i, f i (x i) = 1 := by
  have hex (i : I) : ∃ f : C₀(S, ℝ), f (x i) = 1 := by
    obtain ⟨f, hf, _, hc, _⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton : IsCompact ({x i} : Set S)) isClosed_empty (disjoint_empty _)
    exact ⟨⟨f, hc.is_zero_at_infty⟩, hf (mem_singleton _)⟩
  choose f hf using hex
  exact ⟨f, hf⟩

private theorem exists_tensor_separate {x y : I → S} (h : x ≠ y) :
    ∃ f : I → C₀(S, ℝ), tensor f x = 1 ∧ tensor f y = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  obtain ⟨a, ha⟩ := exists_tensor_one x
  obtain ⟨b, hb, hb', hc, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton : IsCompact ({x i} : Set S))
    (isClosed_singleton : IsClosed ({y i} : Set S)) (disjoint_singleton.mpr hi)
  let f := Function.update a i (⟨b, hc.is_zero_at_infty⟩ : C₀(S, ℝ))
  refine ⟨f, ?_, ?_⟩
  · apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = i
    · subst j
      rw [show f i = (⟨b, hc.is_zero_at_infty⟩ : C₀(S, ℝ)) by simp [f]]
      exact hb (mem_singleton (x i))
    · simpa [f, Function.update_of_ne hj] using ha j
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [show f i = (⟨b, hc.is_zero_at_infty⟩ : C₀(S, ℝ)) by simp [f]]
    exact hb' (mem_singleton (y i))

open OnePoint

private noncomputable def tensorAlgebra : Subalgebra ℝ C(OnePoint (I → S), ℝ) :=
  Algebra.adjoin ℝ (range fun f : I → C₀(S, ℝ) => (tensor f).toOnePoint)

private theorem tensorAlgebra_separates : (tensorAlgebra (I := I) (S := S)).SeparatesPoints := by
  intro x y hxy
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact (hxy rfl).elim
    | coe y =>
      obtain ⟨f, hf⟩ := exists_tensor_one y
      refine ⟨(tensor f).toOnePoint, ⟨_, Algebra.subset_adjoin (mem_range_self f), rfl⟩, ?_⟩
      simp [Finset.prod_eq_one fun i _ => hf i]
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      obtain ⟨f, hf⟩ := exists_tensor_one x
      refine ⟨(tensor f).toOnePoint, ⟨_, Algebra.subset_adjoin (mem_range_self f), rfl⟩, ?_⟩
      simp [Finset.prod_eq_one fun i _ => hf i]
    | coe y =>
      obtain ⟨f, hf, hg⟩ := exists_tensor_separate (fun h => hxy (congrArg OnePoint.some h))
      refine ⟨(tensor f).toOnePoint, ⟨_, Algebra.subset_adjoin (mem_range_self f), rfl⟩, ?_⟩
      simpa only [ZeroAtInftyContinuousMap.toOnePoint_coe, hf, hg] using (one_ne_zero : (1 : ℝ) ≠ 0)

omit [LocallyCompactSpace S] in
private theorem remove_constant_mem_span (g : C(OnePoint (I → S), ℝ))
    (hg : g ∈ tensorAlgebra) : g.toZeroAtInfty ∈ tensorSpan := by
  induction hg using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨f, rfl⟩ := hg
    convert tensor_mem_span f using 1
    ext x
    simp
  | algebraMap r =>
    have he : (algebraMap ℝ C(OnePoint (I → S), ℝ) r).toZeroAtInfty = 0 := by
      ext x; simp
    rw [he]
    exact Submodule.zero_mem _
  | add g h _ _ ihg ihh =>
    rw [ContinuousMap.toZeroAtInfty_add]
    exact Submodule.add_mem _ ihg ihh
  | mul g h _ _ ihg ihh =>
    have he : (g * h).toZeroAtInfty = g.toZeroAtInfty * h.toZeroAtInfty +
        g ∞ • h.toZeroAtInfty + h ∞ • g.toZeroAtInfty := by
      ext x
      simp
      ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ (tensorSpan_mul ihg ihh)
      (Submodule.smul_mem _ _ ihh)) (Submodule.smul_mem _ _ ihg)

/-- Stone--Weierstrass on the one-point compactification gives uniform tensor approximation. -/
theorem exists_tensorSpan_near (f : C₀(I → S, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ tensorSpan, ‖g - f‖ < ε := by
  classical
  by_cases hI : IsEmpty I
  · let _ : IsEmpty I := hI
    let a : I → S := fun i => isEmptyElim i
    let b : I → C₀(S, ℝ) := fun i => isEmptyElim i
    have he : f = f a • tensor b := by
      ext x
      rw [Subsingleton.elim x a]
      simp [b]
    refine ⟨f, ?_, by simpa using hε⟩
    rw [he]
    exact Submodule.smul_mem _ _ (tensor_mem_span b)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    tensorAlgebra tensorAlgebra_separates f.toOnePoint (ε / 3) (by positivity)
  refine ⟨g.1.toZeroAtInfty, remove_constant_mem_span _ g.2, ?_⟩
  have hnorm : ‖g.1.toZeroAtInfty - f‖ ≤ 2 * (ε / 3) := by
    apply (BoundedContinuousFunction.norm_le (show 0 ≤ 2 * (ε / 3) by positivity)).mpr
    intro x
    change ‖g.1 x - g.1 ∞ - f x‖ ≤ _
    have hx : ‖g.1 x - f x‖ ≤ ‖g.1 - f.toOnePoint‖ := by
      simpa using ContinuousMap.norm_coe_le_norm (g.1 - f.toOnePoint) (x : OnePoint (I → S))
    have hinf : ‖g.1 ∞‖ ≤ ‖g.1 - f.toOnePoint‖ := by
      simpa using ContinuousMap.norm_coe_le_norm (g.1 - f.toOnePoint) (∞ : OnePoint (I → S))
    rw [show g.1 x - g.1 ∞ - f x = (g.1 x - f x) - g.1 ∞ by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  exact hnorm.trans_lt (by linarith)

end SpontaneousStochasticity.Deductions.Particles
