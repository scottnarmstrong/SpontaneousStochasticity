module

public import SpontaneousStochasticity.Pairing.Caccioppoli
public import SpontaneousStochasticity.Statements.Defs.OpenCube
import SpontaneousStochasticity.Classical.CubeGeometry
public import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.H1.BasicLemmas
import Homogenization.Sobolev.Foundations.Cutoff.Box

/-! # The interior Caccioppoli estimate on the pairing cubes -/

public section

namespace SpontaneousStochasticity.Pairing

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ}

/-- The inner cube lies in the outer cube. -/
theorem localPairing_inner_subset_outer (r : ℤ) (z : Vec d) :
    openCube z ((3 : ℝ) ^ r) ⊆ openCube z ((3 : ℝ) ^ (r + 1)) := by
  rw [Classical.openCube_eq_supBall z (by positivity),
    Classical.openCube_eq_supBall z (by positivity)]
  exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))

/-- The potential term carries the inverse inner side length, which is the
buffer between the pairing cubes in positive dimension. The divergence
load has no scale factor. -/
theorem pairing_interiorCaccioppoli_scaled (r : ℤ) (z : Vec d) {ν B : ℝ}
    (hν : 0 < ν) (hB₀ : 0 ≤ B) :
    let U := openCube z ((3 : ℝ) ^ (r + 1))
    ∀ {k : CoeffField d},
      (∀ᵐ x ∂volume.restrict U, matTranspose (k x) = -k x) →
      AEStronglyMeasurable (fun x => ν • (1 : Mat d) + k x) (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (ν • (1 : Mat d) + k x)‖ ≤ B) →
      ∀ {F : Vec d → Vec d} (hF : MemVectorL2 U F) {u : H1Function U},
        IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + k x) U u F →
          ‖(u.restrict (Trace.trace_openCube_domain z ((3 : ℝ) ^ r)).isOpen
            (localPairing_inner_subset_outer r z)).gradToHilbertVectorL2‖ ≤
            (1 + (3 + 2 * B) / ν) *
              ((32 * (d : ℝ) / (3 : ℝ) ^ r) * ‖u.toScalarL2‖ + ‖toHilbertVectorL2OfVecField hF‖) := by
  intro U k hk ha hB F hF u hu
  let L : ℝ := (3 : ℝ) ^ r
  let Q := openCube z L
  let lo : Vec d := fun i => z i - L / 2
  let hi : Vec d := fun i => z i + L / 2
  let W := Icc (fun i => lo i - L / 2) (fun i => hi i + L / 2)
  have hL : 0 < L := by positivity
  have hlo : lo ≤ hi := fun i => by dsimp [lo, hi]; linarith
  obtain ⟨η, hη, hrange, hone, hzero, hderiv, _, _⟩ :=
    exists_smoothBoxCutoff lo hi (L / 2) (half_pos hL) hlo
  have hW : tsupport η ⊆ W :=
    closure_minimal (fun x hx => by
      by_contra hn
      exact (Function.mem_support.1 hx) (hzero x hn)) isClosed_Icc
  have hηc : HasCompactSupport η := isCompact_Icc.of_isClosed_subset isClosed_closure hW
  have hηU : tsupport η ⊆ U := hW.trans (fun x hx => by
    intro i _
    have hl := hx.1 i
    have hh := hx.2 i
    change z i - L / 2 - L / 2 ≤ x i at hl
    change x i ≤ z i + L / 2 + L / 2 at hh
    change z i - (3 : ℝ) ^ (r + 1) / 2 < x i ∧ x i < z i + (3 : ℝ) ^ (r + 1) / 2
    rw [zpow_add₀ (by norm_num), zpow_one]
    change z i - L * 3 / 2 < x i ∧ x i < z i + L * 3 / 2
    exact ⟨by linarith only [hl, hL], by linarith only [hh, hL]⟩)
  have hU := Trace.trace_openCube_domain z ((3 : ℝ) ^ (r + 1))
  have hQ := Trace.trace_openCube_domain z L
  obtain ⟨hp, hq, hG, he⟩ := pairing_caccioppoli_cutoff hν hB₀ hU hk ha hB hF hu η hη hηc hηU
  have hηgrad (x : Vec d) : ‖HilbertVec.ofVec (fun i => fderiv ℝ η x (basisVec i))‖ ≤ 32 * d / L := by
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans ?_
    have hb : ‖fun i : Fin d => fderiv ℝ η x (basisVec i)‖ ≤ 16 / (L / 2) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      have hbasis : (basisVec i : Vec d) = Pi.single i 1 := by
        ext j
        simp [basisVec_apply, Pi.single_apply, eq_comm]
      rw [hbasis, Real.norm_eq_abs]
      exact hderiv x i
    calc
      _ ≤ (d : ℝ) * (16 / (L / 2)) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      _ = _ := by ring
  have hqn : ‖toHilbertVectorL2OfVecField hq‖ ≤ (32 * d / L) * ‖u.toScalarL2‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [coeFn_toHilbertVectorL2OfVecField hq, u.coeFn_toScalarL2] with x hx hux
    rw [hx, hux]
    change ‖u.toFun x • HilbertVec.ofVec (fun i => fderiv ℝ η x (basisVec i))‖ ≤ _
    rw [norm_smul, mul_comm (‖u.toFun x‖)]
    exact mul_le_mul_of_nonneg_right (hηgrad x) (norm_nonneg _)
  have hGn : ‖toHilbertVectorL2OfVecField hG‖ ≤ ‖toHilbertVectorL2OfVecField hF‖ := by
    rw [← one_mul ‖toHilbertVectorL2OfVecField hF‖]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [coeFn_toHilbertVectorL2OfVecField hG, coeFn_toHilbertVectorL2OfVecField hF] with x hx hFx
    rw [hx, hFx]
    change ‖η x • HilbertVec.ofVec (F x)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
    exact mul_le_mul_of_nonneg_right (hrange x).2 (norm_nonneg _)
  let uQ := u.restrict hQ.isOpen (localPairing_inner_subset_outer r z)
  have hpe :
      eLpNorm (hilbertifyVecField (fun x => η x • u.grad x)) 2 (volume.restrict Q) =
        eLpNorm (hilbertifyVecField uQ.grad) 2 (volume.restrict Q) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    have hx' (i : Fin d) : x i ∈ Ioo (lo i) (hi i) := hx i (mem_univ i)
    have hηx := hone x ⟨fun i => (hx' i).1.le, fun i => (hx' i).2.le⟩
    change HilbertVec.ofVec (η x • u.grad x) = HilbertVec.ofVec (u.grad x)
    rw [hηx, one_smul]
  have hpn : ‖uQ.gradToHilbertVectorL2‖ ≤ ‖toHilbertVectorL2OfVecField hp‖ := by
    have hh := eLpNorm_mono_measure
      (f := hilbertifyVecField (fun x => η x • u.grad x)) (p := 2)
      (Measure.restrict_mono (localPairing_inner_subset_outer r z)
        (le_rfl : (volume : Measure (Vec d)) ≤ volume))
    rw [hpe, ← Lp.enorm_toLp (memHilbertVectorL2_hilbertifyVecField uQ.grad_memVectorL2),
      ← Lp.enorm_toLp (memHilbertVectorL2_hilbertifyVecField hp)] at hh
    exact (ENNReal.coe_le_coe.mp hh : ‖uQ.gradToHilbertVectorL2‖₊ ≤ ‖toHilbertVectorL2OfVecField hp‖₊)
  exact hpn.trans (he.trans (mul_le_mul_of_nonneg_left (add_le_add hqn hGn) (by positivity)))

/-- The divergence-load interior estimate used to pass to the pairing limit.
Both input norms are on the outer cube. -/
theorem exists_pairing_interiorCaccioppoli (r : ℤ) (z : Vec d)
    {ν B : ℝ} (hν : 0 < ν) (hB₀ : 0 ≤ B) :
    let U := openCube z ((3 : ℝ) ^ (r + 1))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : CoeffField d},
      (∀ᵐ x ∂volume.restrict U, matTranspose (k x) = -k x) →
      AEStronglyMeasurable (fun x => ν • (1 : Mat d) + k x) (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, ‖HilbertVec.applyMat (ν • (1 : Mat d) + k x)‖ ≤ B) →
      ∀ {F : Vec d → Vec d} (hF : MemVectorL2 U F) {u : H1Function U},
        IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + k x) U u F →
          ‖(u.restrict (Trace.trace_openCube_domain z ((3 : ℝ) ^ r)).isOpen
            (localPairing_inner_subset_outer r z)).gradToHilbertVectorL2‖ ≤ C *
            (‖u.toScalarL2‖ + ‖toHilbertVectorL2OfVecField hF‖) := by
  let L : ℝ := (3 : ℝ) ^ r
  let D := 32 * (d : ℝ) / L
  let C := (1 + (3 + 2 * B) / ν) * max D 1
  have hC : 0 ≤ C := by dsimp [C, D, L]; positivity
  refine ⟨C, hC, ?_⟩
  intro k hk ha hB F hF u hu
  refine (pairing_interiorCaccioppoli_scaled r z hν hB₀ hk ha hB hF hu).trans ?_
  change (1 + (3 + 2 * B) / ν) * (D * ‖u.toScalarL2‖ + ‖toHilbertVectorL2OfVecField hF‖) ≤ _
  dsimp only [C]
  rw [mul_assoc, mul_add (max D 1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

end SpontaneousStochasticity.Pairing
