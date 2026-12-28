module

public import SpontaneousStochasticity.Interfaces.Domain
public import Homogenization.Sobolev.H1.Definitions
import Homogenization.Ambient.BlockMatrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The unweighted flux pairing on the physical carrier -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal ComplexInnerProductSpace Topology

variable {d : ℕ}

/-- On the region where the cutoff is one, the L² pairing of the localized
viscous gradient with the transposed stream is the physical skew flux
pairing. This also applies to the nonsmooth test used in the energy balance. -/
theorem domain_physical_skew_inner {G : Opens (Vec d)} {W : Set (Vec d)}
    (hWG : W ⊆ (G : Set (Vec d))) (ζ : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (hζW : tsupport (⇑ζ) ⊆ W)
    (w : H1Function (G : Set (Vec d))) (v : Vec d → ℝ)
    (κ : Vec d → Mat d) (ψ : Vec d → Vec d)
    (hψ : ∀ x, x ∉ interior {x | ζ x = 1} → ψ x = 0)
    (g b : Fin d → (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume))
    (hg : ∀ i, ∀ᵐ x ∂volume, g i x = Complex.ofReal
      (ζ (WithLp.ofLp x) * W.indicator (fun y => w.grad y i) (WithLp.ofLp x) +
        fderiv ℝ (⇑ζ) (WithLp.ofLp x) (basisVec i) * v (WithLp.ofLp x)))
    (hb : ∀ i, ∀ᵐ x ∂volume, b i x =
      ∑ j, Complex.ofReal (κ (WithLp.ofLp x) j i) * Complex.ofReal (ψ (WithLp.ofLp x) j)) :
    ∑ i, ⟪g i, b i⟫ =
      Complex.ofReal (∫ x in (G : Set (Vec d)), vecDot (matVecMul (κ x) (w.grad x)) (ψ x)) := by
  let f : (EuclideanSpace ℝ (Fin d)) ≃ᵐ Vec d := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have hf : MeasurePreserving f volume volume := PiLp.volume_preserving_ofLp _
  let F (x : Vec d) := vecDot (matVecMul (κ x) (w.grad x)) (ψ x)
  have hz (x : Vec d) (hx : x ∈ interior {x | ζ x = 1}) : ζ x = 1 :=
    interior_subset (s := {x | ζ x = 1}) hx
  have hW (x : Vec d) (hx : x ∈ interior {x | ζ x = 1}) : x ∈ W :=
    hζW (subset_closure (mem_support.mpr (by rw [hz x hx]; exact one_ne_zero)))
  have hzero (x : Vec d) (hx : x ∉ (G : Set (Vec d))) : F x = 0 := by
    change vecDot (matVecMul (κ x) (w.grad x)) (ψ x) = 0
    rw [hψ x (fun H => hx (hWG (hW x H))), vecDot_zero_right]
  have hI (i : Fin d) : Integrable (fun x : (EuclideanSpace ℝ (Fin d)) => inner ℂ (g i x) (b i x)) volume :=
    L2.integrable_inner (g i) (b i)
  have hpoint : ∀ᵐ x ∂volume, (∑ i, inner ℂ (g i x) (b i x)) = Complex.ofReal (F (f x)) := by
    filter_upwards [ae_all_iff.mpr hg, ae_all_iff.mpr hb] with x hx hx'
    by_cases h : WithLp.ofLp x ∈ interior {y | ζ y = 1}
    · have hloc : (⇑ζ : Vec d → ℝ) =ᶠ[𝓝 (WithLp.ofLp x)] fun _ => 1 :=
        mem_interior_iff_mem_nhds.mp h
      have hder : fderiv ℝ (⇑ζ) (WithLp.ofLp x) = 0 := by
        rw [hloc.fderiv_eq]
        exact fderiv_const_apply (𝕜 := ℝ) (x := WithLp.ofLp x) (1 : ℝ)
      have hgi (i : Fin d) : g i x = Complex.ofReal (w.grad (f x) i) := by
        rw [hx i, hz _ h, hder, zero_apply, zero_mul, add_zero, one_mul, indicator_of_mem (hW _ h)]
        rfl
      have hbi (i : Fin d) : b i x =
          Complex.ofReal (matVecMul (matTranspose (κ (f x))) (ψ (f x)) i) := by
        rw [hx' i, matVecMul, Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (Complex.ofReal_mul _ _).symm
      simp only [hgi, hbi, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum]
      congr 1
      change _ = vecDot (matVecMul (κ (f x)) (w.grad (f x))) (ψ (f x))
      rw [← vecDot_matVecMul_transpose]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · have he : ψ (f x) = 0 := hψ _ h
      have hbi (i : Fin d) : b i x = 0 := by
        rw [hx' i]
        change (∑ j, Complex.ofReal (κ (f x) j i) * Complex.ofReal (ψ (f x) j)) = 0
        simp only [he, Pi.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
      simp only [F, hbi, he, vecDot_zero_right, inner_zero_right, Finset.sum_const_zero, Complex.ofReal_zero]
  calc
    _ = ∫ x : (EuclideanSpace ℝ (Fin d)), ∑ i, inner ℂ (g i x) (b i x) := by
      simp only [L2.inner_def, integral_finsetSum _ (fun i _ => hI i)]
    _ = ∫ x : (EuclideanSpace ℝ (Fin d)), Complex.ofReal (F (f x)) := integral_congr_ae hpoint
    _ = ∫ x : Vec d, Complex.ofReal (F x) := hf.integral_comp f.measurableEmbedding (fun x => Complex.ofReal (F x))
    _ = _ := by
      rw [integral_complex_ofReal, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]

end SpontaneousStochasticity.Domain
