module

public import SpontaneousStochasticity.Resolvent.Energy
public import Homogenization.Geometry.ConvexDomain
import SpontaneousStochasticity.PathResults.Weighted.Products
import Homogenization.Sobolev.Truncation.LevelSets
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy
import Homogenization.Ambient.BlockMatrix

/-! # Testing the Dirichlet equation with nonnegative functions of arbitrary trace -/

public section

namespace SpontaneousStochasticity.PathResults.Weighted

open DivergenceFormProcess.Form Homogenization MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ} {Q : Set (Vec d)} {a : CoeffField d} {g : Vec d → ℝ}

/-- The diagonal of the flux form is independent of the skew part. -/
theorem viscous_diag {k : Mat d} (hk : matTranspose k = -k) (ν : ℝ) (p : Vec d) :
    vecDot (matVecMul (ν • (1 : Mat d) + k) p) p = ν * vecNormSq p := by
  have hs : vecDot (matVecMul k p) p = 0 := by
    have he : vecDot (matVecMul k p) p = -vecDot (matVecMul k p) p := by
      conv_lhs => rw [← vecDot_matVecMul_transpose, hk, neg_matVecMul, vecDot_neg_right, vecDot_comm p]
    linarith only [he]
  rw [add_matVecMul, vecDot_add_left, matVecMul_smul_one, vecDot_smul_left, hs, add_zero]
  rfl

/-- Flux pairing minus the scalar right hand side, before integration. -/
@[expose] noncomputable def residual (a : CoeffField d) (g : Vec d → ℝ)
    (w s : H1Function Q) (x : Vec d) : ℝ :=
  vecDot (matVecMul (a x) (w.grad x)) (s.grad x) - g x * s x

theorem residual_integrable {w : H1Function Q} (hw : IsScalarForcedWeakSolution a Q g w)
    (hF : MemVectorL2 Q (fun x => matVecMul (a x) (w.grad x))) (s : H1Function Q) :
    IntegrableOn (residual a g w s) Q :=
  (integrableOn_vecDot_of_memVectorL2 hF s.grad_memVectorL2).sub (hw.1.integrable_mul s.memL2)

theorem residual_zero (hQ : IsOpenBoundedConvexDomain Q) {w : H1Function Q}
    (hw : IsScalarForcedWeakSolution a Q g w)
    (hF : MemVectorL2 Q (fun x => matVecMul (a x) (w.grad x)))
    (s : H1Function Q) (hs : MemH10 Q s.toFun) :
    (∫ x in Q, residual a g w s x) = 0 := by
  obtain ⟨t, ht⟩ := hs
  have he : t.toH1Function.toFun =ᵐ[volume.restrict Q] s.toFun := EventuallyEq.of_eq ht
  have hgrad := h1grad_ae_eq_of_toFun_ae_eq hQ.isOpen he
  have h : residual a g w s =ᵐ[volume.restrict Q] residual a g w t.toH1Function := by
    filter_upwards [he, hgrad] with x hx hy
    simp only [residual, hx, hy]
  rw [integral_congr_ae h]
  unfold residual
  rw [integral_sub (g := fun x => g x * t x) (integrableOn_vecDot_of_memVectorL2 hF t.toH1Function.grad_memVectorL2)
    (hw.1.integrable_mul t.toH1Function.memL2), hw.2 t, sub_self]

private theorem min_test (hQ : IsOpenBoundedConvexDomain Q)
    (w : H10Function Q) (hw : ∀ᵐ x ∂volume.restrict Q, 0 ≤ w x)
    (s : H1Function Q) (hs : ∀ᵐ x ∂volume.restrict Q, 0 ≤ s x)
    (n : ℕ) :
    ∃ t : H1Function Q, MemH10 Q t.toFun ∧
      ∀ᵐ x ∂volume.restrict Q,
        (s x < n * w x → t x = s x ∧ t.grad x = s.grad x) ∧
        (¬ s x < n * w x → t x = n * w x ∧ t.grad x = (n : ℝ) • w.toH1Function.grad x) := by
  let b := (n : ℝ) • w
  obtain ⟨p, hp, hgp⟩ := exists_h1_max_sub_const hQ (b.toH1Function - s) 0
  let t := b.toH1Function - p
  have ht (x : Vec d) : t x = min (n * w x) (s x) := by
    change (b.toH1Function - p).toFun x = _
    simp only [H1Function.sub_toFun, hp, sub_zero]
    change n * w x - max (n * w x - s x) 0 = _
    rcases le_total (n * w x) (s x) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
  refine ⟨t, memH10_of_abs_le hQ t b ?_, ?_⟩
  · filter_upwards [hw, hs] with x hx hy
    rw [ht, abs_of_nonneg (le_min (by positivity) hy)]
    exact min_le_left _ _
  filter_upwards [hgp] with x hx
  have hgrad : t.grad x = (n : ℝ) • w.toH1Function.grad x - p.grad x := by
    rw [show t = b.toH1Function - p from rfl, H1Function.sub_grad]
    rfl
  simp only [H1Function.sub_grad, H1Function.sub_toFun] at hx
  change p.grad x = {y | 0 < n * w y - s y}.indicator
    (fun y => (n : ℝ) • w.toH1Function.grad y - s.grad y) x at hx
  constructor
  · intro h
    rw [ht, min_eq_right h.le, hgrad, hx, indicator_of_mem
      (show x ∈ {y | 0 < n * w y - s y} from sub_pos.mpr h), sub_sub_cancel]
    exact ⟨rfl, rfl⟩
  · intro h
    rw [ht, min_eq_left (le_of_not_gt h), hgrad, hx, indicator_of_notMem
      (show x ∉ {y | 0 < n * w y - s y} from fun h' => h (sub_pos.mp h')), sub_zero]
    exact ⟨rfl, rfl⟩

/-- A nonnegative Dirichlet solution with nonnegative datum satisfies the
one-sided equation on nonnegative Sobolev tests. On the set where the minimum
selects a multiple of the weight, the discarded energy is nonnegative. -/
theorem residual_nonpos (hQ : IsOpenBoundedConvexDomain Q)
    (w : H10Function Q) (hw : ∀ᵐ x ∂volume.restrict Q, 0 ≤ w x)
    {η : Vec d → ℝ} (hη : MemScalarL2 Q η) (hpos : ∀ᵐ x ∂volume.restrict Q, 0 ≤ η x)
    {c : ℝ} (hc : 0 ≤ c)
    (he : IsScalarForcedWeakSolution a Q (fun x => η x - c * w x) w.toH1Function)
    (hF : MemVectorL2 Q (fun x => matVecMul (a x) (w.toH1Function.grad x)))
    (ha : ∀ x p, 0 ≤ vecDot (matVecMul (a x) p) p)
    (s : H1Function Q) (hs : ∀ᵐ x ∂volume.restrict Q, 0 ≤ s x) :
    (∫ x in Q, residual a (fun y => η y - c * w y) w.toH1Function s x) ≤ 0 := by
  let R := residual a (fun y => η y - c * w y) w.toH1Function
  let M := fun x => η x * s x
  let D := fun x => R s x + M x
  let E := fun n : ℕ => {x | s x < n * w x}
  have iM : IntegrableOn M Q := hη.integrable_mul s.memL2
  have iD : IntegrableOn D Q := (residual_integrable he hF s).add iM
  have iE (n : ℕ) : IntegrableOn ((E n).indicator D) Q :=
    iD.indicator₀ (s.memL2.aestronglyMeasurable.nullMeasurableSet_lt
      (w.toH1Function.memL2.const_mul (n : ℝ)).aestronglyMeasurable)
  have hb (n : ℕ) : (∫ x in Q, (E n).indicator D x) ≤ ∫ x in Q, M x := by
    obtain ⟨t, ht, ht'⟩ := min_test hQ w hw s hs n
    have hrt : IntegrableOn (R t) Q := residual_integrable he hF t
    calc
      _ ≤ ∫ x in Q, R t x + M x := by
        apply integral_mono_ae (iE n) (hrt.add iM)
        filter_upwards [ht', hw, hpos] with x hx hxw hxη
        rw [Pi.add_apply]
        by_cases h : s x < n * w x
        · rw [indicator_of_mem (show x ∈ E n from h)]
          obtain ⟨hv, hg⟩ := hx.1 h
          simp only [D, R, residual, hv, hg, le_refl]
        · rw [indicator_of_notMem (show x ∉ E n from h)]
          obtain ⟨hv, hg⟩ := hx.2 h
          dsimp only [R, residual, M]
          rw [hg, vecDot_smul_right, hv]
          have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (ha x (w.toH1Function.grad x))
          have h2 := mul_nonneg hxη (sub_nonneg.mpr (le_of_not_gt h))
          have h3 := mul_nonneg (mul_nonneg hc hxw) (mul_nonneg (Nat.cast_nonneg n) hxw)
          linarith only [h1, h2, h3]
      _ = _ := by
        rw [integral_add hrt iM, show (∫ x in Q, R t x) = 0 from residual_zero hQ he hF t ht,
          zero_add]
  have hlim : Tendsto (fun n => ∫ x in Q, (E n).indicator D x) atTop (𝓝 (∫ x in Q, D x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
      (fun n => (iE n).aestronglyMeasurable) iD.norm _
    · filter_upwards [hw, grad_ae_zero_on_level_set hQ w.toH1Function 0] with x hx hg
      rcases hx.eq_or_lt with hz | hp
      · have hD : D x = 0 := by
          dsimp only [D, R, residual, M]
          rw [hg hz.symm, matVecMul_zero, vecDot_zero_left, ← hz]
          ring
        simp only [indicator_apply, hD, ite_self]
        exact tendsto_const_nhds
      · apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (s x / w x))]
          with n hn
        exact (indicator_of_mem (show x ∈ E n from (div_lt_iff₀ hp).mp hn) D).symm
    · exact fun n => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
  have h := le_of_tendsto hlim (Eventually.of_forall hb)
  unfold D at h
  rw [integral_add (residual_integrable he hF s) iM] at h
  exact nonpos_of_add_le_left h

end SpontaneousStochasticity.PathResults.Weighted
