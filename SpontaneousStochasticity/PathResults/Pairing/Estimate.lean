module

public import SpontaneousStochasticity.PathResults.Pairing.Heat
import SpontaneousStochasticity.PathResults.Pairing.Integration
import SpontaneousStochasticity.PathResults.Pairing.Duality
import SpontaneousStochasticity.Sharp.Green.Duality
import SpontaneousStochasticity.Viscous.Exist.Representative

/-! # The two errors from replacing the adjoint transition by heat -/

public section

namespace SpontaneousStochasticity.PathResults.Pairing

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ} {z : Vec d} {r a h : ℝ}
  {f g : Wave d} {G R : Wave d → Wave d}

abbrev cost (Q : Set (Vec d)) (a h : ℝ) (g : Wave d) :=
  2*a * supQ Q (lap g) + h*a^2 * supQ Q (lap (lap g))

abbrev factor (z : Vec d) (r a h : ℝ) (G R : Wave d → Wave d) (g : Wave d) :=
  let Q := openCube z r
  r^d * (greenNorm Q G).toReal * (greenNorm Q R).toReal * cost Q a h g

theorem supQ_nonneg (Q : Set (Vec d)) (f : Wave d) : 0 ≤ supQ Q f := ENNReal.toReal_nonneg

private theorem ae_error {M : Vec d → PathLaw d} {s : ℝ}
    (ha : 0 < a) (hs : s ∈ Ioc 0 h) (C : Control (openCube z r) R)
    (hc : comparisonAtTime z r a s M R g) :
    let Q := openCube z r
    ∀ᵐ x ∂volume.restrict Q, ‖(killedAt Q M s g - dirichletHeat z r a g s) x‖ ≤
      (greenNorm Q R).toReal * cost Q a h g := by
  let Q := openCube z r
  let D := killedAt Q M s g - dirichletHeat z r a g s
  have hc' : eLpNorm D ∞ (volume.restrict Q) ≤ greenNorm Q R * ENNReal.ofReal (cost Q a h g) := by
    refine hc.2.2.trans (mul_le_mul_right (ENNReal.ofReal_mono ?_) _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)) ENNReal.toReal_nonneg)
  have he : ∀ᵐ x ∂volume.restrict Q, ‖D x‖ₑ ≤ eLpNorm D ∞ (volume.restrict Q) := by
    rw [eLpNorm_exponent_top hc.2.1.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have hp : 0 ≤ cost Q a h g := add_nonneg
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    (mul_nonneg (mul_nonneg (hs.1.le.trans hs.2) (sq_nonneg _)) ENNReal.toReal_nonneg)
  filter_upwards [he] with x hx
  have he' := ENNReal.toReal_mono (ENNReal.mul_ne_top C.finite.ne ENNReal.ofReal_ne_top)
    (hx.trans hc')
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] at he'

/-- The error for one Green load is bounded by the volume times both
operator norms and the cost of the adjoint test. -/
theorem compare_pair {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (hr : 0 < r) (ha : 0 < a)
    {s : ℝ} (hs : s ∈ Ioc 0 h) (C : Control (openCube z r) G) (K : Control (openCube z r) R)
    (ht : smoothTest (openCube z r) g)
    (hu : Continuous (dirichletHeat z r a g s))
    (hc : comparisonAtTime z r a s (livePathLawFor hd hg (Gauge.negateOmegaReg j) ν) R g)
    (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x ∈ openCube z r, ‖f x‖ ≤ B) :
    let Q := openCube z r
    let L := livePathLawFor hd hg j ν
    ‖(∫ x in Q, g x * killedAt Q L s (G f) x) -
      (∫ x in Q, dirichletHeat z r a g s x * G f x)‖ ≤ factor z r a h G R g * B := by
  let Q := openCube z r
  let M := livePathLawFor hd hg (Gauge.negateOmegaReg j) ν
  let D := killedAt Q M s g - dirichletHeat z r a g s
  let := Green.finite_cube z r
  have hm := mem_cont z r hf
  have hG := C.cont _ hm
  have he := (adjoint hd hg j ν hr s hG (C.zero _ hm) ht).2
  have hbound := C.estimate hm hB
    ((ae_restrict_mem (viscousCube_domain z r).1.measurableSet).mono hb)
  have hi : Integrable D (volume.restrict Q) := hc.2.1.integrable (by simp)
  have hi' := hi.mul_bdd hG.aestronglyMeasurable (ae_of_all _ hbound)
  have ht' : Integrable (fun x => dirichletHeat z r a g s x * G f x)
      (volume.restrict Q) := (cube_int z r (hu.mul hG)).integrable
  have e : (fun x => killedAt Q M s g x * G f x) =
      fun x => D x * G f x + dirichletHeat z r a g s x * G f x := by
    funext x
    simp only [D, Pi.sub_apply, sub_mul, sub_add_cancel]
  dsimp only
  rw [he, e, integral_add hi' ht', add_sub_cancel_right]
  have H : ∀ᵐ x ∂volume.restrict Q, ‖D x * G f x‖ ≤
      ((greenNorm Q R).toReal * cost Q a h g) * ((greenNorm Q G).toReal * B) := by
    filter_upwards [ae_error ha hs K hc] with x hx
    rw [norm_mul]
    exact mul_le_mul hx (hbound x) (norm_nonneg _) ((norm_nonneg _).trans hx)
  apply (norm_integral_le_of_norm_le_const H).trans
  rw [measureReal_restrict_apply_univ, Green.cube_size z hr]
  unfold factor
  dsimp only [Q]
  exact le_of_eq (by ring)

/-- Combine the endpoint error and the integrated error, retaining the
single diffusivity factor on the first derivative of the forward test. -/
theorem combine {A E T U V : ℂ} {P J : ℝ → ℂ} {b c k : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hp : IntegrableOn P (Ioc 0 h)) (hj : IntegrableOn J (Ioc 0 h))
    (hA : A = (a : ℂ) * E - (a : ℂ) * T + (a : ℂ)^2 * ∫ s in Ioc 0 h, P s)
    (hV : (a : ℂ) * U - (a : ℂ) * T = (a : ℂ)^2 * V - (a : ℂ)^2 * ∫ s in Ioc 0 h, J s)
    (he : ‖E - U‖ ≤ k * b) (hi : ∀ s ∈ Ioc 0 h, ‖P s - J s‖ ≤ k * c) :
    ‖A - (a : ℂ)^2 * V‖ ≤ k * (a * b + h*a^2 * c) := by
  have H := norm_setIntegral_le_of_norm_le_const
    (f := fun s => P s - J s) (μ := volume) measure_Ioc_lt_top hi
  rw [Real.volume_real_Ioc, sub_zero, max_eq_left hh.le] at H
  have e : A - (a : ℂ)^2 * V =
      (a : ℂ) * (E - U) + (a : ℂ)^2 * ∫ s in Ioc 0 h, (P s - J s) := by
    rw [integral_sub hp.integrable hj.integrable, hA]
    linear_combination hV
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg ha.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left he ha.le)
    (mul_le_mul_of_nonneg_left H (sq_nonneg _))).trans (le_of_eq (by ring))

end

end SpontaneousStochasticity.PathResults.Pairing
