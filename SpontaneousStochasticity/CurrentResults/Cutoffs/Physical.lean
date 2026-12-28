module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
public import Homogenization.Sobolev.Foundations.CoerciveH1
import SpontaneousStochasticity.Rigidity.Energy
import SpontaneousStochasticity.Twoform.Flux
import SpontaneousStochasticity.Yaglom.Local.Sobolev

/-! # Energy and negative Sobolev estimates on a subcube of the resolvent domain -/

public section

namespace SpontaneousStochasticity.CurrentResults.Cutoffs

open Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped ENNReal

variable {d : ℕ} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} {k : OmegaReg d γ}
  {ν : PosReal} {G : Set (Vec d)}

/-- The trial energy of the physical current on a subdomain is bounded by
the doubled viscous dissipation on the full domain. -/
theorem restricted_energy {W : Opens (Vec d)} (hW : (W : Set (Vec d)) ⊆ G)
    (w : H1Function G) (j : CurrentWithDivergence W)
    (hj : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), j.1.1 x =
      HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (w.grad x))) :
    (currentEnergy hg k ν (w.restrict W.isOpen hW) j).toReal ≤
      2 * ν.1 * ‖w.gradToHilbertVectorL2‖ ^ 2 := by
  have he := (Rigidity.rigidity_currentEnergy_of_physical hg k ν (w.restrict W.isOpen hW) j
    (by
      filter_upwards [hj] with x hx
      rw [hx, Twoform.twoform_matVecMul_viscous]
      rfl)).1
  have hn : (eLpNorm (fun x => WithLp.toLp 2 (w.grad x)) 2
      (volume.restrict (W : Set (Vec d)))).toReal ≤ ‖w.gradToHilbertVectorL2‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae w.coeFn_gradToHilbertVectorL2]
    refine ENNReal.toReal_mono ?_ (eLpNorm_mono_measure _ (Measure.restrict_mono hW le_rfl))
    exact (eLpNorm_congr_ae w.coeFn_gradToHilbertVectorL2).symm.trans_ne (Lp.eLpNorm_ne_top _)
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ν.2.le, ENNReal.toReal_ofNat]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hn 2)
    (mul_nonneg (by norm_num) ν.2.le)

private theorem component_le (b : Fin d → ℝ) (i : Fin d) :
    b i ≤ Real.sqrt (∑ l, b l ^ 2) := by
  have h : b i ^ 2 ≤ ∑ l, b l ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (b l)) (Finset.mem_univ i)
  exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h)

/-- Proposition 2.13 applied to the physical current, with a common upper
bound S on the cell factor. The restriction need not have zero trace. -/
theorem physical_gradient {M : ℕ+} {t a K S A : ℝ} {B : ℝ → ℝ}
    (ht : 0 < t) (ht' : t < 1 - a / 2) (hB : 0 ≤ B t) (hK : 1 ≤ K) (hS : K ≤ S)
    (hc : GradientBounds hg k ν M K a A B)
    (hW : (triadicCube d M : Set (Vec d)) ⊆ G)
    (f : ScalarL2 G) (w : H1Function G) (j : CurrentWithDivergence (triadicCube d M))
    (hj : ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), j.1.1 x =
      HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (w.grad x)))
    (he : 2 * ν.1 * ‖w.gradToHilbertVectorL2‖ ^ 2 ≤ ‖f‖ ^ 2)
    (hdiv : ‖j.1.2‖ ≤ 2 * ‖f‖) (i : Fin d) :
    HasSobolevNormLE (t - 1) ((triadicCube d M : Set (Vec d)).indicator (fun x => w.grad x i))
      ((1 + 3 * B t) * S * ‖f‖) := by
  obtain ⟨b, hb, hsum⟩ :=
    (hc (w.restrict (triadicCube d M).isOpen hW) j).2.2 t ht ht'
  apply local_sobolev_weaken (hb i)
  refine ((component_le b i).trans hsum).trans ?_
  have hE := (Real.sqrt_le_sqrt ((restricted_energy hW w j hj).trans he)).trans_eq
    (Real.sqrt_sq (norm_nonneg f))
  have hs : Real.sqrt K ≤ S := (Real.sqrt_le_self_iff.mpr (Or.inr hK)).trans hS
  have hs₀ := zero_le_one.trans (hK.trans hS)
  calc
    _ ≤ B t * (S * ‖f‖ + S * (2 * ‖f‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hs hE (Real.sqrt_nonneg _) hs₀)
        (mul_le_mul hS hdiv (norm_nonneg _) hs₀)) hB
    _ = (3 * B t) * S * ‖f‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hs₀) (norm_nonneg _)

/-- Conversion of the exponential dependence on cube index into a power
of the radius, uniform over the chosen viscosity indices. -/
theorem scale_bound {δ ρ k U : ℝ} {M : ℕ+} (hδ : 0 < δ) (hρ : 1 ≤ ρ)
    (hm : (3 : ℝ) ^ M.val ≤ 6 * ρ) (hk : 1 ≤ k) (hu : k ≤ U) :
    1 ≤ (3 : ℝ) ^ (δ * M.val) * k ∧
    (3 : ℝ) ^ (δ * M.val) * k ≤ 6 ^ δ * U * ρ ^ δ := by
  refine ⟨one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity)) hk, ?_⟩
  have hρ' := zero_le_one.trans hρ
  rw [mul_comm δ, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
  calc
    _ ≤ (6 * ρ) ^ δ * U := mul_le_mul (Real.rpow_le_rpow (by positivity) hm hδ.le) hu
      (zero_le_one.trans hk) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hρ']; ring

end SpontaneousStochasticity.CurrentResults.Cutoffs
