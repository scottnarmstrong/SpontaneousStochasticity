module

public import Homogenization.Sobolev.H1.Definitions
public import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Ambient.BlockMatrix
import SpontaneousStochasticity.Perturb.SmoothLoad

/-! # Bilinear calculus for the child remainders -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization

private theorem localBlock_integrableGradProduct {d : ℕ} {Q W : Set (Vec d)}
    (hQ : Q ⊆ W) (ψ : Vec d → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (u v : H1Function W) :
    IntegrableOn (fun x => ψ x * vecDot (u.grad x) (v.grad x)) Q := by
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous hψ
  exact ((integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).mono_set hQ).bdd_mul
    hψ.aestronglyMeasurable (Filter.Eventually.of_forall hK)

private noncomputable def localBlock_pairingLinearLeft {d : ℕ} {Q W : Set (Vec d)}
    (hQ : Q ⊆ W) (ψ : Vec d → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (s : ℝ) (v : H1Function W) : H1Function W →ₗ[ℝ] ℝ where
  toFun u := s * volumeAverage Q (fun x => ψ x * vecDot (u.grad x) (v.grad x))
  map_add' u w := by
    change s * volumeAverage Q (fun x => ψ x * vecDot ((u + w).grad x) (v.grad x)) = _
    simp only [H1Function.add_grad, vecDot_add_left, mul_add, volumeAverage]
    rw [integral_add (localBlock_integrableGradProduct hQ ψ hψ hc u v)
      (localBlock_integrableGradProduct hQ ψ hψ hc w v)]
    ring
  map_smul' c u := by
    change s * volumeAverage Q (fun x => ψ x * vecDot ((c • u).grad x) (v.grad x)) = _
    simp only [H1Function.smul_grad, vecDot_smul_left, volumeAverage, RingHom.id_apply, smul_eq_mul]
    have he (x : Vec d) : ψ x * (c * vecDot (u.grad x) (v.grad x)) =
        c * (ψ x * vecDot (u.grad x) (v.grad x)) := by ring
    simp_rw [he, integral_const_mul]
    ring

/-- The normalized weighted gradient pairing is bilinear on the child
Dirichlet space, with the normalization of the core cube. -/
noncomputable def localBlock_pairingLinear {d : ℕ} {Q W : Set (Vec d)}
    (hQ : Q ⊆ W) (ψ : Vec d → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (s : ℝ) : H1Function W →ₗ[ℝ] H1Function W →ₗ[ℝ] ℝ where
  toFun u := localBlock_pairingLinearLeft hQ ψ hψ hc s u
  map_add' u w := by
    ext v
    change s * volumeAverage Q (fun x => ψ x * vecDot (v.grad x) ((u + w).grad x)) = _
    have hh := (localBlock_pairingLinearLeft hQ ψ hψ hc s v).map_add u w
    change s * volumeAverage Q (fun x => ψ x * vecDot ((u + w).grad x) (v.grad x)) =
      s * volumeAverage Q (fun x => ψ x * vecDot (u.grad x) (v.grad x)) +
        s * volumeAverage Q (fun x => ψ x * vecDot (w.grad x) (v.grad x)) at hh
    simpa only [localBlock_pairingLinearLeft, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      vecDot_comm (v.grad _)] using hh
  map_smul' c u := by
    ext v
    have hh := (localBlock_pairingLinearLeft hQ ψ hψ hc s v).map_smul c u
    change s * volumeAverage Q (fun x => ψ x * vecDot ((c • u).grad x) (v.grad x)) =
      c * (s * volumeAverage Q (fun x => ψ x * vecDot (u.grad x) (v.grad x))) at hh
    simpa only [localBlock_pairingLinearLeft, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, vecDot_comm (v.grad _), smul_eq_mul, RingHom.id_apply] using hh

/-- The linear pairing agrees with the physical signed gradient product. -/
theorem localBlock_pairingLinear_apply {d : ℕ} {Q W : Set (Vec d)}
    (hQ : Q ⊆ W) (ψ : Vec d → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (s : ℝ) (u v : H1Function W) :
    localBlock_pairingLinear hQ ψ hψ hc s u v =
      s * volumeAverage Q (fun x => ψ x * vecDot (u.grad x) (v.grad x)) := by
  change s * volumeAverage Q (fun x => ψ x * vecDot (v.grad x) (u.grad x)) = _
  simp only [vecDot_comm (v.grad _)]

/-- Error made by replacing each finite linear combination by its
specified basis part. The two mixed terms have the linear error and the
last term has the product of the two error sizes. -/
theorem localBlock_linearPairingRemainder_le {E ι κ : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (S : Finset ι) (T : Finset κ)
    (u : ι → E) (v : κ → E) (p : ι → ℝ) (q : κ → ℝ)
    (c : ι → ℝ) (e : κ → ℝ) (h : ι → Bool) (g : κ → Bool)
    (K : ℝ) (_hK : 0 ≤ K) (_hc : ∀ i ∈ S, 0 ≤ c i) (_he : ∀ j ∈ T, 0 ≤ e j)
    (hB : ∀ i ∈ S, ∀ j ∈ T, |B (u i) (v j)| ≤ K * c i * e j) :
    |B (∑ i ∈ S, p i • u i) (∑ j ∈ T, q j • v j) -
       B (∑ i ∈ S.filter (fun i => h i), p i • u i)
         (∑ j ∈ T.filter (fun j => g j), q j • v j)| ≤
      K * ((∑ i ∈ S.filter (fun i => h i), |p i| * c i) *
            (∑ j ∈ T.filter (fun j => !g j), |q j| * e j) +
          (∑ i ∈ S.filter (fun i => !h i), |p i| * c i) *
            (∑ j ∈ T.filter (fun j => g j), |q j| * e j) +
          (∑ i ∈ S.filter (fun i => !h i), |p i| * c i) *
            (∑ j ∈ T.filter (fun j => !g j), |q j| * e j)) := by
  classical
  let S₀ := S.filter fun i => h i
  let S₁ := S.filter fun i => !h i
  let T₀ := T.filter fun j => g j
  let T₁ := T.filter fun j => !g j
  have hu : (∑ i ∈ S, p i • u i) = (∑ i ∈ S₀, p i • u i) + ∑ i ∈ S₁, p i • u i := by
    rw [show S₁ = S.filter (fun i => ¬ h i) by ext i; simp [S₁]]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hv : (∑ j ∈ T, q j • v j) = (∑ j ∈ T₀, q j • v j) + ∑ j ∈ T₁, q j • v j := by
    rw [show T₁ = T.filter (fun j => ¬ g j) by ext i; simp [T₁]]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsum (A : Finset ι) (H : Finset κ) (hA : A ⊆ S) (hH : H ⊆ T) :
      |B (∑ i ∈ A, p i • u i) (∑ j ∈ H, q j • v j)| ≤
        K * (∑ i ∈ A, |p i| * c i) * (∑ j ∈ H, |q j| * e j) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ H, |∑ i ∈ A, q j * (p i * B (u i) (v j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ H, ∑ i ∈ A, (K * (|p i| * c i)) * (|q j| * e j) := by
        apply Finset.sum_le_sum
        intro j hj
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_mul]
        calc
          _ ≤ |q j| * (|p i| * (K * c i * e j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hB i (hA hi) j (hH hj)) (abs_nonneg _)) (abs_nonneg _)
          _ = _ := by ring
      _ = _ := by simp only [Finset.sum_mul]
  let b s t := B (∑ i ∈ s, p i • u i) (∑ j ∈ t, q j • v j)
  have heq : B (∑ i ∈ S, p i • u i) (∑ j ∈ T, q j • v j) - b S₀ T₀ =
      b S₀ T₁ + b S₁ T₀ + b S₁ T₁ := by
    rw [hu, hv]
    simp only [b, map_add, LinearMap.add_apply]
    ring
  change |B (∑ i ∈ S, p i • u i) (∑ j ∈ T, q j • v j) - b S₀ T₀| ≤ _
  rw [heq]
  refine ((abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)).trans ?_
  have h₀ := hsum S₀ T₁ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h₁ := hsum S₁ T₀ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h₂ := hsum S₁ T₁ (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  exact (add_le_add (add_le_add h₀ h₁) h₂).trans_eq (by ring)

end SpontaneousStochasticity.LocalBlock
