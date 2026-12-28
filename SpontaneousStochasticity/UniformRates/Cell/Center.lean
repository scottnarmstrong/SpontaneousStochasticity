module

public import SpontaneousStochasticity.ABKHomogenization.UpperShellSize
public import SpontaneousStochasticity.Pairing.Basic
public import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
public import Algsuperdiff.Section5.Support.SkewTransfer
public import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Bilinear.UpperShellDivergence
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import SpontaneousStochasticity.Perturb.SmoothLoad
import SpontaneousStochasticity.Cellprob.UpperShellCarrier
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift

/-! # The centered upper-shell load on an interior cell -/

public section

namespace SpontaneousStochasticity.UniformRates.Cell

open ABKHomogenization Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section5.Support
open Bilinear Homogenization MeasureTheory Pairing Perturb Resolvent Set
open scoped ENNReal Matrix.Norms.Elementwise

/-- Remove the constant skew, then transfer the upper shells to the
right hand side with the solution centered at the cell center. -/
theorem center_load {d : ℕ} {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (n : ℤ) (z : Vec d) (ν : ℝ) (adjoint : Bool)
    {W : Set (Vec d)} (u : H1Function W) (g : Vec d → Vec d) :
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    let s : ℝ := if adjoint then -1 else 1
    let κ := Cutoff.cutoff n (Gauge.cutoffSampleOfOmegaReg hγ.1 j)
    let h : CoeffField d := fun x => s • upperShellField j n z x
    ∀ hsub : U ⊆ W,
      let uU := u.restrict (killed_openCube_domain z ((3 : ℝ) ^ (n + 1))).isOpen hsub
      ∀ v : Vec d → ℝ, v =ᵐ[volume.restrict U] uU.toFun → MemVectorL2 U g →
        IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + s • anchoredStream hγ j x) W u g →
        IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + s • κ x) U uU
          (fun x => g x + (v x - v z) • matFieldDiv h x) := by
  intro U s κ h hsub uU v hv hg hu
  have hU := killed_openCube_domain z ((3 : ℝ) ^ (n + 1))
  have hUc := hU.isBoundedDomain.isBounded.isCompact_closure
  let A : CoeffField d := fun x => ν • (1 : Mat d) + s • κ x
  let c := anchoredStream hγ j z - κ z
  obtain ⟨hc, he⟩ := anchoredStream_sub_cutoff_sub_upperShellField hγ j n z
  have hsc : matTranspose (s • c) = -(s • c) := by
    change matTranspose c = -c at hc
    change (s • c).transpose = _
    rw [Matrix.transpose_smul, ← matTranspose, hc, smul_neg]
  have hlocal := isDivFormWeakSolutionOn_sub_const_of_skew hsc
    (isDivFormWeakSolutionOn_restrict hU.isOpen hsub hu)
  have hadd (x : Vec d) : ν • (1 : Mat d) + s • anchoredStream hγ j x - s • c =
      A x + h x := by
    rw [he x]
    change ν • (1 : Mat d) + s • (κ x + upperShellField j n z x + c) - s • c =
      (ν • (1 : Mat d) + s • κ x) + s • upperShellField j n z x
    rw [smul_add, smul_add]
    abel
  have hfull : IsDivFormWeakSolutionOn (fun x => A x + h x) U uU g :=
    (funext hadd) ▸ hlocal
  have hγ' : γ < 1 := hγ.2.trans_lt (by norm_num)
  have hh : ContDiff ℝ 1 h :=
    ((upperShellField_contDiff hγ' j n z).of_le (by norm_num)).const_smul s
  have hskew (x : Vec d) (_ : x ∈ univ) : matTranspose (h x) = -h x := by
    change (s • upperShellField j n z x).transpose = _
    rw [Matrix.transpose_smul, ← matTranspose, Cellprob.cellprob_upperShellField_skew, smul_neg]
  refine Perturb.perturb_recenter_smooth_load isOpen_univ hU.isOpen hUc (subset_univ _)
    hh.contDiffOn hskew (fun i l => ?_) hg hfull hv _
  apply Perturb.perturb_memLp_top_of_continuousOn_closure hU.isOpen.measurableSet hUc
  change ContinuousOn (fun x => (ν • (1 : Mat d)) i l + s * κ x i l) (closure U)
  exact (continuous_const.add
    ((Cutoff.continuous_cutoff_entry n (Gauge.cutoffSampleOfOmegaReg hγ.1 j) i l).const_mul s)).continuousOn

private theorem product_increment {d : ℕ} (a b : ℝ) (u v : HilbertVec d) :
    ‖a • u - b • v‖ ≤ |a - b| * ‖u‖ + |b| * ‖u - v‖ := by
  have h : a • u - b • v = (a - b) • u + b • (u - v) := by
    rw [sub_smul, smul_sub]
    abel
  rw [h]
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le ((a - b) • u) (b • (u - v))

private theorem center_product {d : ℕ} (z : Vec d) {r α A B : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hα₁ : α ≤ 1) (hB : 0 ≤ B)
    {u : Vec d → ℝ} {D : Vec d → Vec d} :
    let U := openCube z r
    pairingHolderSeminormOn U α u < ⊤ →
    (∀ x ∈ U, ‖HilbertVec.ofVec (D x)‖ ≤ A) →
    (∀ x ∈ U, ∀ y ∈ U,
      ‖HilbertVec.ofVec (D x) - HilbertVec.ofVec (D y)‖ ≤ B * euclideanDist x y) →
    pairingHolderSeminormOn U α
      (fun x => HilbertVec.ofVec ((u x - u z) • D x)) ≤
      ENNReal.ofReal ((pairingHolderSeminormOn U α u).toReal * (A + ((d : ℝ) * r) * B)) := by
  intro U hH hnorm hLip
  let P := (pairingHolderSeminormOn U α u).toReal
  let R := (d : ℝ) * r
  let b := u z
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hz : z ∈ U := by
    dsimp only [U]
    rw [Classical.openCube_eq_supBall _ hr]
    exact Metric.mem_ball_self (by positivity)
  have hc : ∀ y ∈ U, |u y - b| ≤ P * R ^ α := by
    intro y hy
    have h := Perturb.perturb_pair_norm_le hH hy hz
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (euclideanDist_nonneg _ _) (Perturb.perturb_cube_diameter hr hy hz) hα.le) hP)
  apply Perturb.perturb_holder_le_of_pairs
  intro x hx y hy
  let t := euclideanDist x y
  have ht := euclideanDist_nonneg x y
  have hpow : t ≤ R ^ (1 - α) * t ^ α := by
    simpa only [Real.rpow_one] using Perturb.perturb_holder_power_le hr hα hα₁ hx hy
  have hrpow : R ^ α * R ^ (1 - α) = R := by
    rcases eq_or_lt_of_le hR with h | h
    · rw [← h, Real.zero_rpow hα.ne', zero_mul]
    · rw [← Real.rpow_add h, add_sub_cancel, Real.rpow_one]
  have hxy := Perturb.perturb_pair_norm_le hH hx hy
  rw [Real.norm_eq_abs] at hxy
  have hmap (x : Vec d) :
      HilbertVec.ofVec ((u x - b) • D x) = (u x - b) • HilbertVec.ofVec (D x) :=
    (HilbertVec.ofVecL d).map_smul _ _
  change ‖HilbertVec.ofVec ((u x - b) • D x) - HilbertVec.ofVec ((u y - b) • D y)‖ ≤ _
  rw [hmap, hmap]
  calc
    _ ≤ |u x - u y| * ‖HilbertVec.ofVec (D x)‖ +
        |u y - b| * ‖HilbertVec.ofVec (D x) - HilbertVec.ofVec (D y)‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        product_increment (u x - b) (u y - b) (HilbertVec.ofVec (D x)) (HilbertVec.ofVec (D y))
    _ ≤ (P * t ^ α) * A + (P * R ^ α) * (B * t) :=
      add_le_add (mul_le_mul hxy (hnorm x hx) (norm_nonneg _)
        (mul_nonneg hP (Real.rpow_nonneg ht _)))
        (mul_le_mul (hc y hy) (hLip x hx y hy) (norm_nonneg _)
          (mul_nonneg hP (Real.rpow_nonneg hR _)))
    _ ≤ (P * t ^ α) * A + (P * R ^ α) * (B * (R ^ (1 - α) * t ^ α)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB)
        (mul_nonneg hP (Real.rpow_nonneg hR _)))
    _ = P * (A + R * B) * t ^ α := by
      linear_combination P * B * t ^ α * hrpow

private theorem signed_matFieldDiv {d : ℕ} {k : CoeffField d}
    (hk : ContDiff ℝ 1 k) (t : ℝ) :
    matFieldDiv (fun x => t • k x) = fun x => t • matFieldDiv k x := by
  funext x l
  rw [matFieldDiv_apply]
  change (∑ i, fderiv ℝ (fun y => t * k y i l) x (basisVec i)) =
    t * ∑ i, fderiv ℝ (fun y => k y i l) x (basisVec i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_const_mul ((contDiff_pi.mp (contDiff_pi.mp hk i) l).differentiable (by norm_num)
    |>.differentiableAt)]
  rfl

/-- The extra contribution of the centered load is bounded by the
solution seminorm times the normalized upper-shell size. -/
theorem center_pair_norm {d : ℕ} {γ : ℝ} (hγ : γ < 1)
    (j : OmegaReg d γ) (n : ℤ) (z : Vec d) {β σ : ℝ}
    (hβ : 0 ≤ β) (hβ₁ : β < 1) (hσ : 0 < σ) (adjoint : Bool)
    (u : Vec d → ℝ) (g : Vec d → Vec d) :
    let U := openCube z ((3 : ℝ) ^ (n + 1))
    let P := pairingHolderSeminormOn U (1 - β) u
    let G := pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g)
    let H := (upperShellSize j n z).toReal
    let h : CoeffField d := fun x => (if adjoint then (-1 : ℝ) else 1) • upperShellField j n z x
    let F (x : Vec d) := g x + (u x - u z) • matFieldDiv h x
    P < ⊤ → G < ⊤ →
      holderPairNorm n β σ U u F ≤ ENNReal.ofReal
        (((3 : ℝ) ^ (-β * (n : ℝ))) * P.toReal *
            (1 + ((d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 6) * H / σ) +
          σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * G.toReal) := by
  intro U P G H h F hP hG
  let a := (3 : ℝ) ^ n
  let r := (3 : ℝ) ^ (n + 1)
  let t : ℝ := if adjoint then -1 else 1
  let D := matFieldDiv (upperShellField j n z)
  let A := (d : ℝ) ^ 2 * a⁻¹ * H
  let B := (d : ℝ) ^ 5 * (a ^ 2)⁻¹ * H
  let C := (d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 6
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hr' : r = 3 * a := by
    dsimp only [r, a]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, mul_comm]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨_, _, hD, hDL⟩ := bilinear_upper_shell_divergence_bounds hγ j n z
  have he : matFieldDiv h = fun x => t • D x :=
    signed_matFieldDiv ((upperShellField_contDiff hγ j n z).of_le (by norm_num)) t
  have ht : ‖t‖ = 1 := by cases adjoint <;> simp [t]
  have he' (x : Vec d) : HilbertVec.ofVec (matFieldDiv h x) = t • HilbertVec.ofVec (D x) := by
    rw [he]
    exact (HilbertVec.ofVecL d).map_smul _ _
  let W (x : Vec d) := HilbertVec.ofVec ((u x - u z) • matFieldDiv h x)
  have hW : pairingHolderSeminormOn U (1 - β) W ≤
      ENNReal.ofReal (P.toReal * (A + ((d : ℝ) * r) * B)) := by
    refine center_product z hr (sub_pos.mpr hβ₁) (sub_le_self _ hβ) hB
      hP ?_ ?_
    · intro x hx
      rw [he', norm_smul, ht, one_mul]
      exact hD x hx
    · intro x hx y hy
      rw [he', he', ← smul_sub, norm_smul, ht, one_mul]
      exact hDL x hx y hy
  have hN : 0 ≤ P.toReal * (A + ((d : ℝ) * r) * B) := by positivity
  have hWfin := hW.trans_lt ENNReal.ofReal_lt_top
  have hF : pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤
      ENNReal.ofReal (G.toReal + P.toReal * (A + ((d : ℝ) * r) * B)) := by
    apply perturb_holder_le_of_pairs
    intro x hx y hy
    have h₁ := perturb_pair_norm_le hG hx hy
    have h₂ := perturb_pair_norm_le hWfin hx hy
    have hw := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
    rw [ENNReal.toReal_ofReal hN] at hw
    change ‖HilbertVec.ofVec (F x) - HilbertVec.ofVec (F y)‖ ≤ _
    have hmap (x : Vec d) : HilbertVec.ofVec (F x) = HilbertVec.ofVec (g x) + W x :=
      (HilbertVec.ofVecL d).map_add _ _
    rw [hmap, hmap, show ∀ v w x y : HilbertVec d, v + w - (x + y) = (v - x) + (w - y)
      from fun v w x y => by abel]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁ (h₂.trans
      (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))))
  have hAB : A + ((d : ℝ) * r) * B = C * a⁻¹ * H := by
    rw [hr']
    dsimp only [A, B, C]
    field_simp
  have hscale : (3 : ℝ) ^ ((1 - β) * (n : ℝ)) * a⁻¹ =
      (3 : ℝ) ^ (-β * (n : ℝ)) := by
    dsimp only [a]
    rw [← Real.rpow_intCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  unfold holderPairNorm
  rw [show pairingHolderSeminormOn U (1 - β) u = P from rfl, ← ENNReal.ofReal_toReal hP.ne]
  refine (add_le_add le_rfl (mul_le_mul_right hF _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [hAB]
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  linear_combination σ⁻¹ * P.toReal * C * H * hscale

end SpontaneousStochasticity.UniformRates.Cell
