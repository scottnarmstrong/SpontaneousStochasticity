module

public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Gauge.Cutoff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Gauge.Recentered
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! # The stream from shells above a cutoff

Subtracting each upper shell's value at the center makes its value series
summable. Its first two derivative series are locally uniformly convergent.
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization Homogenization.Book.Ch02 Filter
open SpontaneousStochasticity.Gauge
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma : ℝ}

/-- The contribution of the shells of index strictly greater than `n`, each
anchored at `z`. -/
@[expose] noncomputable def upperShellField (j : OmegaReg d gamma) (n : ℤ) (z : Vec d) :
    CoeffField d :=
  fun x => ∑' r : ℕ, (j.1 (n + 1 + (r : ℤ)) x - j.1 (n + 1 + (r : ℤ)) z)

private theorem upperShell_locallyUniform {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (e : ℝ) (he : e < 0) (n : ℤ) (z : Vec d) (f : ℤ → Vec d → E)
    (hf : ∀ k : ℕ, vecNorm z < (2 : ℝ) ^ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ l : ℤ, ∀ x : Vec d, vecNorm x < (2 : ℝ) ^ k →
        ‖f l x‖ ≤ C * Real.sqrt (1 + (k : ℝ) + l.natAbs) * (3 : ℝ) ^ (e * (l : ℝ))) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x => ∑ r ∈ Finset.range N, f (n + 1 + (r : ℤ)) x)
      (fun x => ∑' r : ℕ, f (n + 1 + (r : ℤ)) x) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨k, hk⟩ := Viscous.anchoredStream_compact_subset_dyadic (insert z K) (hK.insert z)
  obtain ⟨C, hC, hbound⟩ := hf k (hk _ (Set.mem_insert _ _))
  let b : ℝ := 1 + (k : ℝ) + (n + 1).natAbs
  let A : ℝ := C * (3 : ℝ) ^ (e * ((n + 1 : ℤ) : ℝ))
  apply tendstoUniformlyOn_tsum_nat ((Viscous.anchoredStream_summable_shellWeight he b).mul_left A)
  intro r x hx
  have hc : ((n + 1 + (r : ℤ) : ℤ) : ℝ) = ((n + 1 : ℤ) : ℝ) + r := by push_cast; rfl
  have hr : ((n + 1 + (r : ℤ)).natAbs : ℝ) ≤ ((n + 1).natAbs : ℝ) + r := by
    exact_mod_cast (Int.natAbs_add_le (n + 1) (r : ℤ))
  have hb : (1 : ℝ) ≤ 1 + (k : ℝ) + (n + 1 + (r : ℤ)).natAbs :=
    (le_add_of_nonneg_right (Nat.cast_nonneg k)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hs : Real.sqrt (1 + (k : ℝ) + (n + 1 + (r : ℤ)).natAbs) ≤ b + r :=
    (Real.sqrt_le_self_iff.2 (Or.inr hb)).trans (by dsimp only [b]; linarith only [hr])
  refine (hbound _ x (hk _ (Set.mem_insert_of_mem _ hx))).trans ?_
  rw [hc, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  dsimp only [A]
  calc
    _ ≤ C * (b + r) * (3 ^ (e * ((n + 1 : ℤ) : ℝ)) * 3 ^ (e * (r : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) (by positivity)
    _ = _ := by ring

/-- The upper-shell value series converges locally uniformly. -/
theorem upperShellField_tendstoLocallyUniformly (hg : gamma < 1)
    (j : OmegaReg d gamma) (n : ℤ) (z : Vec d) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x => ∑ r ∈ Finset.range N,
        (j.1 (n + 1 + (r : ℤ)) x - j.1 (n + 1 + (r : ℤ)) z))
      (upperShellField j n z) atTop := by
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_value_deriv_bound j.2
  refine upperShell_locallyUniform (gamma - 1) (sub_neg.mpr hg) n z
    (fun l x => j.1 l x - j.1 l z) ?_
  intro k hz
  refine ⟨C * (2 * (2 : ℝ) ^ k), mul_nonneg hC (by positivity), ?_⟩
  intro l x hx
  let U := {y : Vec d | vecNorm y < (2 : ℝ) ^ k}
  have hm := (Model.omegaBall_convex (d := d) ((2 : ℝ) ^ k)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => ((j.1 l).hasFDerivAt y).hasFDerivWithinAt)
    (fun y hy => (hbound k l y hy).2) (show z ∈ U from hz) (show x ∈ U from hx)
  have hd : ‖x - z‖ ≤ 2 * (2 : ℝ) ^ k := by
    have hx' := (ShellField.norm_vec_le_vecNorm x).trans hx.le
    have hz' := (ShellField.norm_vec_le_vecNorm z).trans hz.le
    linarith only [norm_sub_le x z, hx', hz']
  exact hm.trans (calc
    C * Real.sqrt (1 + (k : ℝ) + l.natAbs) * (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) *
          ‖x - z‖ ≤
        C * Real.sqrt (1 + (k : ℝ) + l.natAbs) * (3 : ℝ) ^ ((gamma - 1) * (l : ℝ)) *
          (2 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring)

private theorem upperShell_deriv_tendsto (hg : gamma < 1) (j : OmegaReg d gamma) (n : ℤ) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x => ∑ r ∈ Finset.range N, (j.1 (n + 1 + (r : ℤ))).deriv x)
      (fun x => ∑' r : ℕ, (j.1 (n + 1 + (r : ℤ))).deriv x) atTop := by
  have : @CompleteSpace (Vec d →L[ℝ] Mat d) PseudoMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Vec d →L[ℝ] Mat d))
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_value_deriv_bound j.2
  exact upperShell_locallyUniform (gamma - 1) (sub_neg.mpr hg) n 0
    (fun l x => (j.1 l).deriv x) (fun k _ => ⟨C, hC, fun l x hx => (hbound k l x hx).2⟩)

private theorem upperShell_secondDeriv_tendsto (hg : gamma < 1)
    (j : OmegaReg d gamma) (n : ℤ) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x => ∑ r ∈ Finset.range N, (j.1 (n + 1 + (r : ℤ))).secondDeriv x)
      (fun x => ∑' r : ℕ, (j.1 (n + 1 + (r : ℤ))).secondDeriv x) atTop := by
  have hComplete : CompleteSpace (Vec d →L[ℝ] Mat d) :=
    ContinuousLinearMap.instCompleteSpace
  have hSMul : ContinuousSMul ℝ (Vec d →L[ℝ] Mat d) :=
    ContinuousLinearMap.continuousSMul
  have hComplete' : CompleteSpace (Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :=
    @ContinuousLinearMap.instCompleteSpace ℝ ℝ _ _ (RingHom.id ℝ)
      (Vec d) (Vec d →L[ℝ] Mat d) _ _ _ _ _ _ _ _ _ _ hSMul hComplete
  obtain ⟨C, hC, hbound⟩ := Model.omegaReg_iff_bounds.mp j.2
  refine @upperShell_locallyUniform d _ _ hComplete'
    (gamma - 2) (by linarith only [hg]) n 0
    (fun l x => (j.1 l).secondDeriv x) (fun k _ => ⟨C, hC, ?_⟩)
  intro l x hx
  have hb := (hbound k l x hx).2.2
  rw [Model.omegaRegWeight, Nat.cast_ofNat, ← mul_assoc] at hb
  exact hb

private theorem upperShell_hasFDerivAt (hg : gamma < 1) (j : OmegaReg d gamma)
    (n : ℤ) (z x : Vec d) :
    HasFDerivAt (upperShellField j n z) (∑' r : ℕ, (j.1 (n + 1 + (r : ℤ))).deriv x) x := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun N y => ∑ r ∈ Finset.range N,
      (j.1 (n + 1 + (r : ℤ)) y - j.1 (n + 1 + (r : ℤ)) z)) isOpen_univ
    (upperShell_deriv_tendsto hg j n).tendstoLocallyUniformlyOn ?_ ?_ (Set.mem_univ x)
  · intro N y _
    exact HasFDerivAt.fun_sum fun r _ => ((j.1 (n + 1 + (r : ℤ))).hasFDerivAt y).sub_const _
  · intro y hy
    exact (upperShellField_tendstoLocallyUniformly hg j n z).tendstoLocallyUniformlyOn.tendsto_at hy

private theorem upperShell_deriv_hasFDerivAt (hg : gamma < 1) (j : OmegaReg d gamma)
    (n : ℤ) (x : Vec d) :
    HasFDerivAt (fun y => ∑' r : ℕ, (j.1 (n + 1 + (r : ℤ))).deriv y)
      (∑' r : ℕ, (j.1 (n + 1 + (r : ℤ))).secondDeriv x) x := by
  refine hasFDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun N y => ∑ r ∈ Finset.range N, (j.1 (n + 1 + (r : ℤ))).deriv y) isOpen_univ
    (upperShell_secondDeriv_tendsto hg j n).tendstoLocallyUniformlyOn ?_ ?_ (Set.mem_univ x)
  · intro N y _
    exact HasFDerivAt.fun_sum fun r _ => (j.1 (n + 1 + (r : ℤ))).deriv_hasFDerivAt y
  · intro y hy
    exact (upperShell_deriv_tendsto hg j n).tendstoLocallyUniformlyOn.tendsto_at hy

/-- The first and second derivatives are the corresponding upper-shell series. -/
theorem upperShellField_derivatives (hg : gamma < 1) (j : OmegaReg d gamma)
    (n : ℤ) (z x : Vec d) :
    fderiv ℝ (upperShellField j n z) x =
      (∑' r : ℕ, (j.1 (n + 1 + (r : ℤ))).deriv x) ∧
    fderiv ℝ (fderiv ℝ (upperShellField j n z)) x =
      (∑' r : ℕ, (j.1 (n + 1 + (r : ℤ))).secondDeriv x) := by
  refine ⟨(upperShell_hasFDerivAt hg j n z x).fderiv, ?_⟩
  rw [funext fun y => (upperShell_hasFDerivAt hg j n z y).fderiv]
  exact (upperShell_deriv_hasFDerivAt hg j n x).fderiv

/-- The local uniform convergence of the two derivative series, with the
classical derivatives of the sum identified as their limits. -/
theorem upperShellField_derivatives_tendstoLocallyUniformly (hg : gamma < 1)
    (j : OmegaReg d gamma) (n : ℤ) (z : Vec d) :
    TendstoLocallyUniformly
      (fun N : ℕ => fun x => ∑ r ∈ Finset.range N, (j.1 (n + 1 + (r : ℤ))).deriv x)
      (fderiv ℝ (upperShellField j n z)) atTop ∧
    TendstoLocallyUniformly
      (fun N : ℕ => fun x => ∑ r ∈ Finset.range N, (j.1 (n + 1 + (r : ℤ))).secondDeriv x)
      (fderiv ℝ (fderiv ℝ (upperShellField j n z))) atTop := by
  constructor
  · rw [funext fun x => (upperShellField_derivatives hg j n z x).1]
    exact upperShell_deriv_tendsto hg j n
  · exact (upperShell_secondDeriv_tendsto hg j n).congr_right
      (fun x => (upperShellField_derivatives hg j n z x).2.symm)

/-- In particular, the upper-shell sum is twice continuously differentiable. -/
theorem upperShellField_contDiff (hg : gamma < 1) (j : OmegaReg d gamma)
    (n : ℤ) (z : Vec d) : ContDiff ℝ 2 (upperShellField j n z) := by
  apply (contDiff_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨_, ?_, upperShell_hasFDerivAt hg j n z⟩
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨_, ?_, upperShell_deriv_hasFDerivAt hg j n⟩
  exact (upperShell_secondDeriv_tendsto hg j n).continuous
    (Eventually.of_forall fun N => continuous_finsetSum (Finset.range N)
      fun r _ => (j.1 (n + 1 + (r : ℤ))).secondDeriv.continuous).frequently

private theorem upperShell_finiteSum (j : ShellSequence d) (n : ℤ) (N : ℕ) (x : Vec d) :
    finiteShellIncrement j n (n + (N : ℤ)) x =
      ∑ r ∈ Finset.range N, j (n + 1 + (r : ℤ)) x := by
  rw [finiteShellIncrement_apply]
  refine Finset.sum_nbij' (fun l : ℤ => (l - n - 1).toNat)
    (fun r : ℕ => n + 1 + (r : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_Ioc] at hl
    rw [Finset.mem_range]
    omega
  · intro r hr
    simp only [Finset.mem_range] at hr
    rw [Finset.mem_Ioc]
    omega
  · intro l hl
    simp only [Finset.mem_Ioc] at hl
    omega
  · intro r _
    omega
  · intro l hl
    simp only [Finset.mem_Ioc] at hl
    rw [show n + 1 + (((l - n - 1).toNat : ℕ) : ℤ) = l by omega]
    rfl

/-- Removing the stationary cutoff and the upper-shell sum leaves the value
of their difference at the center, a constant skew matrix. -/
theorem anchoredStream_sub_cutoff_sub_upperShellField
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (n : ℤ) (z : Vec d) :
    let omega := cutoffSampleOfOmegaReg hg.1 j
    let c := anchoredStream hg j z - cutoff n omega z
    matTranspose c = -c ∧ ∀ x : Vec d,
      anchoredStream hg j x = cutoff n omega x + upperShellField j n z x + c := by
  intro omega c
  constructor
  · change (anchoredStream hg j z - cutoff n omega z).transpose = _
    rw [Matrix.transpose_sub,
      show (anchoredStream hg j z).transpose = _ from Viscous.anchoredStream_skew hg j z,
      cutoff_skew, neg_sub_neg]
    exact (neg_sub _ _).symm
  · intro x
    have hg' : gamma < 1 := hg.2.trans_lt (by norm_num)
    have hshift : Tendsto (fun N : ℕ => n + (N : ℤ)) atTop atTop := by
      refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b - n).toNat, ?_⟩
      intro N hN
      omega
    have h := (recenteredCutoff_tendstoLocallyUniformly hg j).tendstoLocallyUniformlyOn
      (s := Set.univ)
    have h₁ := ((h.tendsto_at (Set.mem_univ x)).sub
      (h.tendsto_at (Set.mem_univ z))).comp hshift
    have h₂ := (upperShellField_tendstoLocallyUniformly hg' j n z).tendstoLocallyUniformlyOn
      (s := Set.univ) |>.tendsto_at (Set.mem_univ x)
    have h₂' := h₂.const_add (cutoff n omega x - cutoff n omega z)
    have hc (N : ℕ) : cutoff (n + (N : ℤ)) omega x - cutoff (n + (N : ℤ)) omega z =
        cutoff n omega x - cutoff n omega z +
          ∑ r ∈ Finset.range N, (j.1 (n + 1 + (r : ℤ)) x - j.1 (n + 1 + (r : ℤ)) z) := by
      have hb := cutoff_add_finiteShellIncrement omega (n := n) (m := n + (N : ℤ)) (by omega)
      have hbx := congrArg (fun a : RegCoeffField d => a x) hb
      have hbz := congrArg (fun a : RegCoeffField d => a z) hb
      change cutoff n omega x + finiteShellIncrement j.1 n (n + (N : ℤ)) x =
        cutoff (n + (N : ℤ)) omega x at hbx
      change cutoff n omega z + finiteShellIncrement j.1 n (n + (N : ℤ)) z =
        cutoff (n + (N : ℤ)) omega z at hbz
      rw [← hbx, ← hbz, upperShell_finiteSum, upperShell_finiteSum, Finset.sum_sub_distrib]
      abel
    have he := tendsto_nhds_unique (h₁.congr (fun N => by
      dsimp only [Function.comp_apply]
      rw [sub_sub_sub_cancel_right]
      exact hc N)) h₂'
    change anchoredStream hg j x = _ + (anchoredStream hg j z - cutoff n omega z)
    exact sub_eq_iff_eq_add.mp he |>.trans (by abel)

end SpontaneousStochasticity.ABKHomogenization
