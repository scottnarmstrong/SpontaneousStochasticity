module

public import SpontaneousStochasticity.Deductions.Commutator.Vector
import SpontaneousStochasticity.Endpoint.ContinuousRepresentative
import SpontaneousStochasticity.Endpoint.ModulusHolder

/-! # Matrix estimates with a uniform energy constant -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open scoped SchwartzMap Convolution ContDiff
open MeasureTheory.Measure Function LineDeriv TemperedDistribution

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

open scoped Matrix.Norms.Elementwise
local notation "Y" => EuclideanSpace ℂ (Fin d)
local notation "e" i => EuclideanSpace.single (𝕜 := ℝ) i 1
local notation "B" => besselPotential E ℂ
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

open scoped Real

@[expose] def totalCost (a : E → ℝ) (A : ℝ) :=
  ∑ _i : Fin d, ∑ j : Fin d, commCost a A (e j)

theorem totalCost_nonneg (a : E → ℝ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ totalCost a A := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have := derivCost_nonneg a (e j)
  unfold commCost
  positivity

theorem scalar_entry (hpos : Positive (d := d)) (hneg : Negative (d := d)) (hpl : ∀ u : L², ‖𝓕 u‖ = ‖u‖)
    {γ A M : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hA : 0 ≤ A) (hM : 0 ≤ M)
    {b : E → Mat} (hbound : ∀ x, ‖b x‖ ≤ M)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ A * endpointModulus γ l)
    (i j : Fin d) : ∃ T : L² →L[ℂ] L², Multiplies (3 * γ / 4) (fun x => b x i j) T ∧
      (∀ (D : 𝓢'(E, ℂ)) (v : L²), B (-(3 * γ / 4)) D = ι₂ v →
        ∃ J : 𝓢'(E, ℂ), B (-(3 * γ / 4)) J = ι₂ (ContinuousLinearMap.adjoint T v)) ∧
      (∀ x, ‖b x i j‖ ≤ M) ∧ (∀ l x y, ‖y-x‖ ≤ (2 : ℝ)⁻¹ ^ l →
        ‖b y i j - b x i j‖ ≤ A * endpointModulus γ l) := by
  have he (x : E) := (Matrix.norm_entry_le_entrywise_sup_norm (b x) (i := i) (j := j)).trans (hbound x)
  have ht (l : ℕ) (x y : E) (h : ‖x-y‖ ≤ (2 : ℝ)⁻¹ ^ l) :=
    (Matrix.norm_entry_le_entrywise_sup_norm (b x - b y) (i := i) (j := j)).trans (hmod l x y h)
  obtain ⟨T, hT, hd⟩ := multiplier hpos hneg hpl hg hg' (b := fun x => b x i j) hA hM he ht
  exact ⟨T, hT, hd, he, fun l x y => ht l y x⟩

theorem matrix_bounds (hpos : Positive (d := d)) (hneg : Negative (d := d)) (hpl : ∀ u : L², ‖𝓕 u‖ = ‖u‖)
    {γ A M : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hA : 0 ≤ A) (hM : 0 ≤ M)
    {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Metric.closedBall 0 1)
    (hn : ∀ x, 0 ≤ a x) (hi : (∫ x, a x) = 1)
    {κ b : E → Mat} (hb : Continuous b) (hκ : b =ᵐ[volume] κ) (hbound : ∀ x, ‖b x‖ ≤ M)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ A * endpointModulus γ l)
    {u : L²} (hu : MemLogarithmicEndpoint γ u) :
    let θ := 3 * γ / 4
    ∃ (T : Fin d → Fin d → (L² →L[ℂ] L²))
      (J : Fin d → Fin d → 𝓢'(E, ℂ)) (z : Fin d → Fin d → L²),
      (∀ i j,
        B (-θ) (lineDerivOp (e j) (ι₂ u)) = ι₂ (z i j) ∧
        (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
          (∀ᵐ y ∂volume, g y = κ y i j • f y) → B θ (ι₂ g) = ι₂ x → T i j t = x) ∧
        B (-θ) (J i j) = ι₂ (ContinuousLinearMap.adjoint (T i j) (z i j))) ∧
      ∀ n : ℕ,
        let F := fun x => (WithLp.toLp 2 fun i =>
          (∑ j, J i j) (test (kernel_smooth ha n) (kernel_compact hs n) x) -
            ∑ j, b x i j • grad (kernel a n) u (e j) x : Y)
        MemLp F 2 volume ∧ lpNorm F 2 volume ≤
          totalCost a A * cost γ n * envelope γ (coeff γ u) n := by
  intro θ
  choose T hT hd hB hL using scalar_entry hpos hneg hpl hg hg' hA hM hbound hmod
  choose J z hz hj hf using fun i j => scalar_flux ha hs hn hi (hb.matrix_elem i j) hg hg'
    hA (hL i j) (hB i j) (hT i j) (hd i j) hu (m := e j) (by simp)
  refine ⟨T, J, z, fun i j => ⟨hz i j, ?_, hj i j⟩, ?_⟩
  · intro f t g x h₁ h₂ h₃
    apply (hT i j).1 f t g x h₁ _ h₃
    filter_upwards [hκ, h₂] with y hy hy'
    rw [hy, hy']
  · intro n F
    let ψ := test (kernel_smooth ha n) (kernel_compact hs n)
    let f := fun i j (x : E) => J i j (ψ x) - b x i j • grad (kernel a n) u (e j) x
    have hr (i : Fin d) := pointwise_sum (f := f i) fun j => (hf i j n).1
    have hx := vector_norm (f := fun i x => ∑ j, f i j x) fun i => (hr i).1
    have he : F = fun x => (WithLp.toLp 2 fun i => ∑ j, f i j x : Y) := by
      funext x
      simp only [F, f, ψ, distribution_sum, Finset.sum_sub_distrib]
    rw [he]
    refine ⟨hx.1, hx.2.trans ?_⟩
    rw [totalCost, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    refine (hr i).2.trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (hf i j n).2

end

end SpontaneousStochasticity.Deductions.Commutator
