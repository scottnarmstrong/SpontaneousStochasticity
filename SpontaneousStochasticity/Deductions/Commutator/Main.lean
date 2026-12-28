module

public import SpontaneousStochasticity.Deductions.InterfacesSteps
public import SpontaneousStochasticity.Deductions.Commutator.Matrix
public import SpontaneousStochasticity.Endpoint.DistributionMollifier
import all SpontaneousStochasticity.Deductions.InterfacesSteps
import SpontaneousStochasticity.Endpoint.ContinuousRepresentative
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Lemma 10.8 for general kernels and the domain specialization -/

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

theorem gradient_vector {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) {a : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Metric.closedBall 0 1) {C : ℝ} (hC : 0 < C)
    (hdec : ∀ n l : ℕ, ∀ ξ ∈ shell l, ‖𝓕 (Complex.ofReal ∘ kernel a n) ξ‖ ≤
      C * ((2 : ℝ)⁻¹ ^ (l - n)) ^ 2)
    {u : L²} (hu : MemLogarithmicEndpoint γ u) (n : ℕ) :
    let G := fun x => (WithLp.toLp 2 fun i : Fin d => grad (kernel a n) u (e i) x : Y)
    MemLp G 2 volume ∧ lpNorm G 2 volume ≤
      (d * (C * (4 * π))) * freq γ n * envelope γ (coeff γ u) n := by
  intro G
  have ht := (summable_endpoint_weighted_convolution hg (coeff γ u)
    (coeff_nonneg γ u) (scale_sum hg' hu).1).1 n
  have he (i : Fin d) := grad_estimate (kernel_smooth ha n) (kernel_compact hs n) hg' u n
    (m := e i) (by simp) hC (hdec n) ht
  have H := vector_norm (f := fun i => grad (kernel a n) u (e i)) fun i => (he i).1
  refine ⟨H.1, H.2.trans ((Finset.sum_le_sum fun i _ => (he i).2).trans_eq ?_)⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Lemma 10.8. Smooth unit-mass kernels give a harmonic commutator series
bounded by the logarithmic endpoint energy, uniformly in the field and datum. -/
theorem commutator_of_inputs (hpos : Positive (d := d)) (hneg : Negative (d := d))
    (hpl : ∀ u : L², ‖𝓕 u‖ = ‖u‖) : commutatorStmt d := by
  intro γ hg hg' a ha hn hs hi K
  let ψ := fun n => test (kernel_smooth ha n) (kernel_compact hs n)
  refine ⟨ψ, fun n x y => test_apply _ _ x y, ?_⟩
  intro A hA
  obtain ⟨C, hC, hdec⟩ := kernel_decay ha hs
  let P := totalCost a A
  let Q := d * (C * (4 * π))
  have hp := totalCost_nonneg a hA
  have hq : 0 ≤ Q := by unfold Q; positivity
  refine ⟨(1 + P * Q) * factor γ, mul_pos (by unfold P; positivity) (factor_pos γ), ?_⟩
  intro κ hκ hm hmod
  obtain ⟨M, hM⟩ := hm
  let k : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ := fun x i j => κ x i j
  obtain ⟨b, hb, he, hbound, hmod'⟩ := exists_continuous_representative_of_dyadic_ae hg
    k (show Measurable k from hκ) A (max M 0) hA (hM.mono fun x hx => hx.trans (le_max_left _ _)) hmod
  have hbκ : (b : E → Mat) =ᵐ[volume] κ := he
  refine ⟨b, hbκ, hb, fun u hu => ?_⟩
  obtain ⟨T, J, z, hJ, hF⟩ := matrix_bounds hpos hneg hpl hg hg' hA (le_max_right M 0)
    ha hs hn hi hb hbκ hbound hmod' hu
  have hG := gradient_vector hg hg' ha hs hC hdec hu
  refine ⟨T, J, z, hJ, fun n => ⟨(hF n).1, (hG n).1⟩, ?_⟩
  exact weighted_series hg hg' hu hp hq (fun n => lpNorm_nonneg) (fun n => lpNorm_nonneg)
    (fun n => (hF n).2) (fun n => (hG n).2)

/-- Lemma 10.8 with the Sobolev multiplier theorems and Plancherel isometry applied. -/
theorem commutator : commutatorStmt d :=
  commutator_of_inputs (d := d) (fun ht hb h' =>
    exists_positive_bessel_multiplier («E» := E) ht hb h') (fun ht hb h' =>
    exists_negative_bessel_multiplier («E» := E) ht hb h') Lp.norm_fourier_eq

theorem kernel_zero_eq : kernel (d := d) (dyadicMollifier 0) = dyadicMollifier := by
  ext n x
  simp [kernel, dyadicMollifier]

/-- Lemma 10.8 for the compact unit bump used in the domain argument. -/
theorem exists_endpoint_commutator_sum {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    (κ : E → Matrix (Fin d) (Fin d) ℝ) (hκ : Measurable κ) (A M : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hbound : ∀ᵐ x ∂volume, ‖κ x‖ ≤ M)
    (hmod : ∀ l y, ‖y‖ ≤ (2 : ℝ)⁻¹ ^ l →
      ∀ᵐ x ∂volume, ‖κ (x - y) - κ x‖ ≤ A * endpointModulus gamma l) :
    ∃ b : E → Matrix (Fin d) (Fin d) ℝ, b =ᵐ[volume] κ ∧ Continuous b ∧
      ∀ (u : L²), MemLogarithmicEndpoint gamma u →
        let θ := 3 * gamma / 4
        ∃ (T : Fin d → Fin d → (L² →L[ℂ] L²))
          (J : Fin d → Fin d → 𝓢'(E, ℂ)) (z : Fin d → Fin d → L²),
          (∀ i j,
            B (-θ) (lineDerivOp (e j) (ι₂ u)) = ι₂ (z i j) ∧
            (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
              (∀ᵐ y ∂volume, g y = κ y i j • f y) → B θ (ι₂ g) = ι₂ x → T i j t = x) ∧
            B (-θ) (J i j) = ι₂ (ContinuousLinearMap.adjoint (T i j) (z i j))) ∧
          let g := fun (n : ℕ) (x : E) (i : Fin d) =>
            fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x (e i)
          let F := fun (n : ℕ) (x : E) => (WithLp.toLp 2 fun i =>
            dyadicSmoothDistribution n (∑ j, J i j) x -
              ∑ j, b x i j • g n x j : Y)
          let G := fun (n : ℕ) (x : E) => (WithLp.toLp 2 (g n x) : Y)
          (∀ n, MemLp (F n) 2 volume ∧ MemLp (G n) 2 volume) ∧
          Summable (fun n : ℕ => lpNorm (F n) 2 volume * lpNorm (G n) 2 volume / (1 + (n : ℝ))) := by
  let a := (dyadicMollifier 0 : E → ℝ)
  have hs : tsupport a ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (dyadicMollifier_eq_zero 0 (by simpa using h.le))
  obtain ⟨ψ, hψ, h⟩ := commutator (d := d) gamma hγ hγ' a (dyadicMollifier_contDiff 0)
    (dyadicMollifier_nonneg 0) hs (integral_dyadicMollifier 0)
  have ht : ψ = dyadicMollifierTest := by
    ext n x y
    rw [hψ, dyadicMollifierTest_apply]
    simp [a, dyadicMollifier]
  obtain ⟨_, _, hc⟩ := h A hA
  obtain ⟨b, he, hb, hu⟩ := hc κ hκ ⟨max 0 M, by rwa [max_eq_right hM]⟩ hmod
  refine ⟨b, he, hb, fun u hlog => ?_⟩
  obtain ⟨T, J, z, hz, hm, ht', _⟩ := hu u hlog
  rw [ht] at hm ht'
  refine ⟨T, J, z, hz, ?_⟩
  have heq (n : ℕ) :
      (fun w => ∫ y, ((2 : ℝ) ^ (n*d) * a ((2 : ℝ) ^ n • (w-y))) • u y) =
        dyadicSmooth n (u : E → ℂ) := by
    rw [dyadicSmooth, ← kernel_zero_eq, ← convolution_flip]
    rfl
  simp only [heq, dyadicSmoothDistribution] at hm ht' ⊢
  exact ⟨hm, ht'⟩

end

end SpontaneousStochasticity.Deductions.Commutator
