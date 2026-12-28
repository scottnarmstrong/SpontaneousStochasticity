module

public import Homogenization.Sobolev.Foundations.CoerciveH1
public import Homogenization.Sobolev.L2Ambient
public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
import SpontaneousStochasticity.Cellpair.ProjectionPairing
import SpontaneousStochasticity.Twoform.Flux

/-! # The molecular part of the current in local pairings -/

public section

namespace SpontaneousStochasticity.Domain

open Cellpair Filter Homogenization MeasureTheory TopologicalSpace
open scoped ENNReal Topology

variable {d : ℕ}

/-- The molecular part of the current tends to zero against uniformly
L²-bounded tests by the viscous energy bound. -/
theorem domain_molecular_pairing_tendsto_zero {G : Set (Vec d)}
    (ν : ℕ → ℝ) (hν : Tendsto ν atTop (𝓝 0)) (hν₀ : ∀ n, 0 ≤ ν n)
    (w : ℕ → H1Function G) (F : ℝ) (hF : 0 ≤ F)
    (hE : ∀ n, 2 * ν n * ‖(w n).gradToHilbertVectorL2‖ ^ 2 ≤ F ^ 2)
    (ψ : ℕ → Vec d → Vec d) (hψ : ∀ n, MemVectorL2 G (ψ n))
    (M : ℝ) (hM : ∀ n, ‖toHilbertVectorL2OfVecField (hψ n)‖ ≤ M) :
    Tendsto (fun n => ν n * ∫ x in G, vecDot ((w n).grad x) (ψ n x)) atTop (𝓝 0) := by
  have hb (n : ℕ) : Real.sqrt (ν n) * ‖(w n).gradToHilbertVectorL2‖ ≤ F := by
    have H := hE n
    have hp : ν n * ‖(w n).gradToHilbertVectorL2‖ ^ 2 ≤ F ^ 2 :=
      (le_mul_of_one_le_left (mul_nonneg (hν₀ n) (sq_nonneg _)) (by norm_num : (1 : ℝ) ≤ 2)).trans
        (by rwa [← mul_assoc])
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hF
    rw [mul_pow, Real.sq_sqrt (hν₀ n)]
    exact hp
  have hlim := ((Real.continuous_sqrt.tendsto 0).comp hν).mul_const (F * M)
  simp only [Real.sqrt_zero, zero_mul] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  have h := abs_integral_cellpair_vecDot_le (w n).grad_memVectorL2 (hψ n)
  change |∫ x in G, vecDot ((w n).grad x) (ψ n x)| ≤
    ‖(w n).gradToHilbertVectorL2‖ * ‖toHilbertVectorL2OfVecField (hψ n)‖ at h
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hν₀ n), ← Real.sq_sqrt (hν₀ n)]
  calc
    _ ≤ Real.sqrt (ν n) ^ 2 * (‖(w n).gradToHilbertVectorL2‖ * M) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)))
        (sq_nonneg _)
    _ = Real.sqrt (ν n) * ((Real.sqrt (ν n) * ‖(w n).gradToHilbertVectorL2‖) * M) := by ring
    _ ≤ Real.sqrt (ν n) * (F * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb n) ((norm_nonneg _).trans (hM n)))
        (Real.sqrt_nonneg _)

/-- Pairing the local physical current splits into molecular and skew
pairings on the bounded cube. The skew integrand is integrable because
the current and the molecular part are both in L². -/
theorem domain_current_pairing_split {G U : Set (Vec d)} (hUG : U ⊆ G)
    (w : H1Function G) (ν : ℝ) (κ : Vec d → Mat d)
    (J : HilbertVectorL2 U) (hJ : ∀ᵐ x ∂volume.restrict U,
      J x = HilbertVec.ofVec (matVecMul (ν • (1 : Mat d) + κ x) (w.grad x)))
    (ψ : Vec d → Vec d) (hψ : MemVectorL2 U ψ) :
    (∫ x in U, vecDot (fun i => J x i) (ψ x)) =
      ν * (∫ x in U, vecDot (w.grad x) (ψ x)) +
        ∫ x in U, vecDot (matVecMul (κ x) (w.grad x)) (ψ x) := by
  let F (x : Vec d) : Vec d := fun i => J x i
  have hF : MemVectorL2 U F :=
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp' (Lp.memLp J)
  have hw : MemVectorL2 U w.grad := w.grad_memVectorL2.mono_measure (Measure.restrict_mono hUG le_rfl)
  let A (x : Vec d) := vecDot (F x) (ψ x)
  let B (x : Vec d) := ν * vecDot (w.grad x) (ψ x)
  let C (x : Vec d) := vecDot (matVecMul (κ x) (w.grad x)) (ψ x)
  have he : A =ᵐ[volume.restrict U] fun x => B x + C x := by
    filter_upwards [hJ] with x hx
    dsimp only [A, B, C, F]
    rw [hx]
    change vecDot (matVecMul (ν • (1 : Mat d) + κ x) (w.grad x)) (ψ x) = _
    rw [Twoform.twoform_matVecMul_viscous, vecDot_add_left, vecDot_smul_left]
  have hA := integrableOn_vecDot_of_memVectorL2 hF hψ
  have hB := (integrableOn_vecDot_of_memVectorL2 hw hψ).const_mul ν
  have hC : IntegrableOn C U volume := (hA.sub hB).congr (he.mono fun x hx => by
    change A x - B x = C x
    rw [hx, add_sub_cancel_left])
  change (∫ x in U, A x) = _
  rw [integral_congr_ae he, integral_add hB hC, integral_const_mul]

end SpontaneousStochasticity.Domain
