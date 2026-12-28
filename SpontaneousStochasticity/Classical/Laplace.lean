module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Uniqueness from positive integer Laplace discounts -/

public section

open Set MeasureTheory Real
open scoped BigOperators

namespace SpontaneousStochasticity.Classical

private abbrev LaplaceBox (k : ℕ) := Fin k → Icc (0 : ℝ) 1

private noncomputable def laplaceCoord {k : ℕ} (i : Fin k) : C(LaplaceBox k, ℝ) :=
  ⟨fun t ↦ t i, continuous_subtype_val.comp (continuous_apply i)⟩

private noncomputable def laplaceExp {k : ℕ} (s : Fin k → ℝ)
    (hs : s ∈ Ici 0) : LaplaceBox k :=
  fun i ↦ ⟨exp (-s i), (exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (hs i))⟩

private theorem laplace_weight_integrable (k : ℕ) :
    IntegrableOn (fun s : Fin k → ℝ ↦ exp (-∑ i, s i)) (Ici 0) := by
  rw [IntegrableOn, show (Ici 0 : Set (Fin k → ℝ)) = univ.pi (fun _ ↦ Ici 0) by
    ext x; simp [Pi.le_def], volume_pi, Measure.restrict_pi_pi]
  simp_rw [← Finset.sum_neg_distrib, exp_sum]
  exact Integrable.fintype_prod fun _ ↦
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_neg_Ioi 0)

private theorem laplace_orthant_closure (k : ℕ) :
    (Ici 0 : Set (Fin k → ℝ)) ⊆ closure (interior (Ici 0)) := by
  have hc : Convex ℝ (Ici (0 : Fin k → ℝ)) := convex_Ici _
  rw [hc.closure_interior_eq_closure_of_nonempty_interior]
  · exact subset_closure
  · have ho : IsOpen (univ.pi (fun _ : Fin k ↦ Ioi (0 : ℝ))) :=
      isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioi)
    have hs : (univ.pi (fun _ : Fin k ↦ Ioi (0 : ℝ))) ⊆ Ici (0 : Fin k → ℝ) := by
      intro x hx
      change ∀ i, 0 ≤ x i
      exact fun i ↦ (hx i (mem_univ i)).le
    apply Set.Nonempty.mono (interior_maximal hs ho)
    exact ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one⟩

/-- Lemma A.2: a bounded continuous function on the orthant is determined by its Laplace transform
at the vectors of positive integers. -/
theorem laplace_transform_uniqueness (k : ℕ+) (φ : (Fin k → ℝ) → ℝ)
    (hφ : ContinuousOn φ (Ici 0))
    (hbounded : ∃ M : ℝ, ∀ s ∈ Ici 0, |φ s| ≤ M)
    (hzero : ∀ discount : Fin k → ℕ+,
      ∫ s in Ici 0, exp (-∑ i, ((discount i : ℕ) : ℝ) * s i) * φ s = 0) :
    EqOn φ 0 (Ici 0) := by
  classical
  let μ : Measure (Fin k → ℝ) := volume.restrict (Ici 0)
  let W (s : Fin k → ℝ) := exp (-∑ i, s i)
  let S : Set (Fin k → ℝ) := Ici 0
  let E (s : Fin k → ℝ) : LaplaceBox k := laplaceExp (fun i ↦ max (s i) 0) (fun _ ↦ le_max_right ..)
  have he (s : Fin k → ℝ) (hs : s ∈ S) (i : Fin k) : (E s i : ℝ) = exp (-s i) := by
    change exp (-max (s i) 0) = _
    rw [max_eq_left (show 0 ≤ s i from hs i)]
  have hE : Continuous E := by
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    change Continuous (fun s : Fin k → ℝ ↦ exp (-max (s i) 0))
    fun_prop
  obtain ⟨M, hM⟩ := hbounded
  have hW : Integrable W μ := laplace_weight_integrable k
  have hφm : AEStronglyMeasurable φ μ :=
    (hφ.aemeasurable measurableSet_Ici).aestronglyMeasurable
  have hWφ : Integrable (fun s ↦ W s * φ s) μ := by
    refine (hW.const_mul M).mono' (hW.aestronglyMeasurable.mul hφm) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM s hs) (exp_pos _).le
  let J (g : C(LaplaceBox k, ℝ)) := ∫ s, (W s * φ s) * g (E s) ∂μ
  have hint (g : C(LaplaceBox k, ℝ)) :
      Integrable (fun s ↦ (W s * φ s) * g (E s)) μ := by
    refine (hWφ.norm.const_mul ‖g‖).mono'
      (hWφ.aestronglyMeasurable.mul (g.continuous.comp hE).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun s ↦ by
      rw [norm_mul, mul_comm ‖g‖]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
  let L : C(LaplaceBox k, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := J
      map_add' := fun g h ↦ by
        change (∫ s, (W s * φ s) * (g (E s) + h (E s)) ∂μ) = J g + J h
        simp_rw [mul_add]
        exact integral_add (hint g) (hint h)
      map_smul' := fun a g ↦ by
        change (∫ s, (W s * φ s) * (a * g (E s)) ∂μ) = a * J g
        simp_rw [mul_left_comm (W _ * φ _) a]
        exact integral_const_mul a _ }
  let F : C(LaplaceBox k, ℝ) →L[ℝ] ℝ :=
    L.mkContinuous (∫ s, ‖W s * φ s‖ ∂μ) fun g ↦
      calc
        ‖J g‖ ≤ ∫ s, ‖(W s * φ s) * g (E s)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ s, ‖g‖ * ‖W s * φ s‖ ∂μ := by
          apply integral_mono (hint g).norm (hWφ.norm.const_mul _)
          intro s
          change ‖W s * φ s * g (E s)‖ ≤ ‖g‖ * ‖W s * φ s‖
          rw [norm_mul, mul_comm ‖g‖]
          exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)
        _ = _ := by rw [integral_const_mul, mul_comm]
  let mon (n : Fin k → ℕ) : C(LaplaceBox k, ℝ) := ∏ i, laplaceCoord i ^ n i
  have hmon (n : Fin k → ℕ) : F (mon n) = 0 := by
    let discount (i : Fin k) : ℕ+ := ⟨n i + 1, Nat.succ_pos _⟩
    change J (mon n) = 0
    rw [← hzero discount]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
    have hpow (i : Fin k) : (exp (-s i)) ^ n i = exp (-((n i : ℝ) * s i)) := by
      rw [← exp_nat_mul]
      congr 1
      ring
    simp only [mon, ContinuousMap.prod_apply, ContinuousMap.pow_apply, laplaceCoord,
      ContinuousMap.coe_mk, he s hs, hpow, ← exp_sum]
    rw [mul_right_comm, ← exp_add]
    congr 2
    dsimp [W, discount]
    push_cast
    simp only [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  let monoids : Submonoid C(LaplaceBox k, ℝ) :=
    { carrier := range mon
      one_mem' := ⟨0, by ext t; simp [mon]⟩
      mul_mem' := by
        rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
        exact ⟨n + m, by simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]⟩ }
  let A := Algebra.adjoin ℝ (monoids : Set C(LaplaceBox k, ℝ))
  have hA : A.SeparatesPoints := by
    intro x y hxy
    have hd : ∃ i, (x i : ℝ) ≠ y i := by
      by_contra! h
      exact hxy (funext fun i ↦ Subtype.ext (h i))
    obtain ⟨i, hi⟩ := hd
    refine ⟨laplaceCoord i, ⟨laplaceCoord i, Algebra.subset_adjoin ?_, rfl⟩, hi⟩
    refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
    unfold mon
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  have hkernel : (A : Set C(LaplaceBox k, ℝ)) ⊆ F.toLinearMap.ker := by
    change A.toSubmodule ≤ F.toLinearMap.ker
    rw [Algebra.adjoin_eq_span, monoids.closure_eq, Submodule.span_le]
    exact fun _ ⟨n, hn⟩ ↦ LinearMap.mem_ker.mpr (hn ▸ hmon n)
  have htest (g : C(LaplaceBox k, ℝ)) : J g = 0 := by
    have hd := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hA g
    have hc : IsClosed (F.toLinearMap.ker : Set C(LaplaceBox k, ℝ)) := F.isClosed_ker
    exact LinearMap.mem_ker.mp (closure_minimal hkernel hc hd)
  intro x hx
  let c (i : Fin k) := exp (-x i) / 2
  let invBox (t : LaplaceBox k) (i : Fin k) := -log (max (c i) (t i : ℝ))
  have hc (i : Fin k) : 0 < c i ∧ c i ≤ 1 :=
    ⟨half_pos (exp_pos _), (half_le_self (exp_pos _).le).trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (hx i)))⟩
  have hinv (t : LaplaceBox k) : invBox t ∈ S := by
    intro i
    exact neg_nonneg.mpr (log_nonpos (le_trans (hc i).1.le (le_max_left ..))
      (max_le (hc i).2 (t i).property.2))
  have hcont : Continuous invBox := by
    apply continuous_pi
    intro i
    have hcc : Continuous (fun t : LaplaceBox k ↦ max (c i) (t i : ℝ)) :=
      continuous_const.max (laplaceCoord i).continuous
    exact (hcc.log fun t ↦ (lt_of_lt_of_le (hc i).1 (le_max_left ..)).ne').neg
  let cut (t : LaplaceBox k) := ∏ i, max ((t i : ℝ) - c i) 0
  have hcut : Continuous cut := continuous_finsetProd _ fun i _ ↦
    (((laplaceCoord i).continuous.sub continuous_const).max continuous_const)
  let g : C(LaplaceBox k, ℝ) :=
    ⟨fun t ↦ cut t * φ (invBox t), hcut.mul (hφ.comp_continuous hcont hinv)⟩
  let f (s : Fin k → ℝ) := (W s * φ s) * g (E s)
  have hcut_nonneg (t : LaplaceBox k) : 0 ≤ cut t :=
    Finset.prod_nonneg fun _ _ ↦ le_max_right ..
  have hformula (s : Fin k → ℝ) (hs : s ∈ S) :
      f s = W s * cut (E s) * (φ s)^2 := by
    by_cases hz : cut (E s) = 0
    · change _ * (cut (E s) * _) = _
      rw [hz, zero_mul, mul_zero, mul_zero, zero_mul]
    · have hleft (i : Fin k) : c i ≤ (E s i : ℝ) := by
        by_contra! hi
        exact hz (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right (sub_nonpos.mpr hi.le)))
      have hid : invBox (E s) = s := by
        ext i
        change -log (max (c i) (E s i : ℝ)) = _
        rw [max_eq_right (hleft i), he s hs, log_exp, neg_neg]
      change _ * (cut (E s) * φ (invBox (E s))) = _
      rw [hid]
      ring
  have hnonneg : 0 ≤ᵐ[μ] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
    change 0 ≤ f s
    rw [hformula s hs]
    exact mul_nonneg (mul_nonneg (exp_pos _).le (hcut_nonneg _)) (sq_nonneg _)
  have hfzero : f =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint g)).mp (htest g)
  have hfc : ContinuousOn f S := by
    have hw : Continuous W := by
      dsimp [W]
      fun_prop
    exact (hw.continuousOn.mul hφ).mul ((g.continuous.comp hE).continuousOn)
  have hfx := Measure.eqOn_of_ae_eq hfzero hfc continuousOn_const (laplace_orthant_closure k) hx
  change f x = 0 at hfx
  rw [hformula x hx] at hfx
  have hp : 0 < cut (E x) := by
    apply Finset.prod_pos
    intro i _
    rw [he x hx]
    exact lt_of_lt_of_le (sub_pos.mpr (half_lt_self (exp_pos _))) (le_max_left ..)
  have hsq := (mul_eq_zero.mp hfx).resolve_left (mul_pos (exp_pos _) hp).ne'
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hsq

end SpontaneousStochasticity.Classical
