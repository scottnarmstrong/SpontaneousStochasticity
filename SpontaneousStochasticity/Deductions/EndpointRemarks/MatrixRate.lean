module

public import SpontaneousStochasticity.Deductions.EndpointRemarks.ScalarRate
import SpontaneousStochasticity.Endpoint.ContinuousRepresentative
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Algebra.Order.Chebyshev

/-! # Finite sums of the scalar frequency estimates -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open FourierTransform Endpoint

open Function MeasureTheory TemperedDistribution LineDeriv
open scoped ENNReal SchwartzMap Matrix.Norms.Elementwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => EuclideanSpace ℂ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ
local notation "e" i => EuclideanSpace.single (𝕜 := ℝ) i 1

private theorem euclidean_single_isometry (i : Fin d) :
    Isometry (fun z : ℂ => (PiLp.single 2 i z : Y)) :=
  Isometry.of_dist_eq (fun x y => PiLp.dist_single_same 2 (fun _ : Fin d => ℂ) i x y)

private theorem memLp_euclidean_single {f : E → ℂ} (hf : MemLp f 2 volume) (i : Fin d) :
    let F : E → Y := fun x => PiLp.single 2 i (f x)
    MemLp F 2 volume ∧ lpNorm F 2 volume = lpNorm f 2 volume := by
  intro F
  have hm : AEStronglyMeasurable F volume :=
    (euclidean_single_isometry i).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have he : eLpNorm F 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae hm hf.aestronglyMeasurable <|
      ae_of_all _ fun x => PiLp.norm_single 2 (fun _ : Fin d => ℂ) i (f x)
  have hF : MemLp F 2 volume := he.trans_lt hf
  exact ⟨hF, congrArg ENNReal.toReal he⟩

private theorem euclidean_eq_sum_single (v : Fin d → ℂ) :
    (WithLp.toLp 2 v : Y) = ∑ i, PiLp.single 2 i (v i) := by
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_sum]
  funext i
  simp [Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]

private theorem lpNorm_finite_pointwise_sum_le {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z]
    {f : ι → E → Z} (hf : ∀ i, MemLp (f i) 2 volume) :
    lpNorm (fun x => ∑ i, f i x) 2 volume ≤ ∑ i, lpNorm (f i) 2 volume := by
  have heq : (fun x => ∑ i, f i x) = ∑ i, f i := by
    funext x
    rw [Finset.sum_apply]
  rw [heq]
  exact lpNorm_sum_le (fun i _ => hf i) (by norm_num)

private theorem lpNorm_euclidean_le {f : Fin d → E → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) :
    MemLp (fun x => WithLp.toLp 2 (fun i => f i x) : E → Y) 2 volume ∧
      lpNorm (fun x => WithLp.toLp 2 (fun i => f i x) : E → Y) 2 volume ≤
        ∑ i, lpNorm (f i) 2 volume := by
  let F (i : Fin d) : E → Y := fun x => PiLp.single 2 i (f i x)
  have heq : (fun x => WithLp.toLp 2 (fun i => f i x) : E → Y) = fun x => ∑ i, F i x := by
    funext x
    exact euclidean_eq_sum_single (fun i => f i x)
  have hF (i : Fin d) := memLp_euclidean_single (hf i) i
  rw [heq]
  refine ⟨memLp_finsetSum _ (fun i _ => (hF i).1), (lpNorm_finite_pointwise_sum_le
    (f := F) (fun i => (hF i).1)).trans_eq ?_⟩
  exact Finset.sum_congr rfl fun i _ => (hF i).2

/-- The entrywise frequency estimates give bounds for the matrix commutator and gradient. -/
theorem matrix_commutator_rate {gamma s : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    (hs : 1 - gamma / 2 < s) (hs' : s < 1)
    (κ : E → Matrix (Fin d) (Fin d) ℝ) (hκ : Continuous κ) (A M : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hbound : ∀ x, ‖κ x‖ ≤ M)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖κ x - κ y‖ ≤ A * endpointModulus gamma l)
    (u v : L²) (hv : B s (ι₂ u) = ι₂ v)
    (hpos : Commutator.Positive (d := d)) (hneg : Commutator.Negative (d := d))
    (hpl : ∀ w : Lp (α := E) ℂ 2 volume, ‖𝓕 w‖ = ‖w‖) :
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
          ∑ j, κ x i j • g n x j : Y)
      let G := fun (n : ℕ) (x : E) => (WithLp.toLp 2 (g n x) : Y)
      ∃ C ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ n : ℕ,
        MemLp (F n) 2 volume ∧ MemLp (G n) 2 volume ∧
        lpNorm (F n) 2 volume ≤ C * (2 : ℝ) ^ (-(gamma + s - 1) * (n : ℝ)) *
          Real.sqrt (1 + (n : ℝ)) ∧
        lpNorm (G n) 2 volume ≤ D * (2 : ℝ) ^ ((1 - s) * (n : ℝ)) := by
  have hentry (i j : Fin d) := scalar_commutator_rate hγ hγ' hs hs'
    (fun x => κ x i j) (hκ.matrix_elem i j) A M hA hM
    (fun x => Matrix.norm_entry_le_entrywise_sup_norm (κ x) |>.trans (hbound x))
    (fun l x y hxy =>
      (show ‖κ x i j - κ y i j‖ = ‖(κ x - κ y) i j‖ from rfl).trans_le
        ((Matrix.norm_entry_le_entrywise_sup_norm (κ x - κ y)).trans (hmod l x y hxy)))
    u v hv (e j) (by simp) hpos hneg hpl
  choose T J z hz hT hJ C hC D hD hbounds using hentry
  refine ⟨T, J, z, fun i j => ⟨hz i j, hT i j, hJ i j⟩, ?_⟩
  let g (n : ℕ) (i : Fin d) (x : E) := fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x (e i)
  let F (n : ℕ) (i j : Fin d) (x : E) :=
    dyadicSmoothDistribution n (J i j) x - κ x i j • g n j x
  let G (n : ℕ) (x : E) : Y := WithLp.toLp 2 fun i => g n i x
  let K (n : ℕ) (x : E) : Y := WithLp.toLp 2 fun i => ∑ j, F n i j x
  have hgL (n : ℕ) (i : Fin d) : MemLp (g n i) 2 volume := (hbounds i i n).2.1
  have hKL (n : ℕ) (i : Fin d) :
      MemLp (fun x => ∑ j, F n i j x) 2 volume :=
    memLp_finsetSum _ (fun j _ => (hbounds i j n).1)
  have hK (n : ℕ) : MemLp (K n) 2 volume ∧
      lpNorm (K n) 2 volume ≤ ∑ i, ∑ j, lpNorm (F n i j) 2 volume := by
    obtain ⟨hk, hkl⟩ := lpNorm_euclidean_le (hKL n)
    exact ⟨hk, hkl.trans (Finset.sum_le_sum fun i _ => by
      exact lpNorm_finite_pointwise_sum_le (fun j => (hbounds i j n).1))⟩
  have hG (n : ℕ) : MemLp (G n) 2 volume ∧ lpNorm (G n) 2 volume ≤ ∑ i, lpNorm (g n i) 2 volume :=
    lpNorm_euclidean_le (hgL n)
  have heq (n : ℕ) : (fun x => (WithLp.toLp 2 fun i =>
      dyadicSmoothDistribution n (∑ j, J i j) x - ∑ j, κ x i j • g n j x : Y)) = K n := by
    funext x
    ext i
    change (∑ j, J i j) (dyadicMollifierTest n x) - ∑ j, κ x i j • g n j x =
      ∑ j, (J i j (dyadicMollifierTest n x) - κ x i j • g n j x)
    rw [sum_apply, ← Finset.sum_sub_distrib]
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg (fun j _ => hC i j),
    ∑ i, D i i, Finset.sum_nonneg fun i _ => hD i i, fun n => ?_⟩
  let K' (x : E) : Y := WithLp.toLp 2 fun i =>
    dyadicSmoothDistribution n (∑ j, J i j) x - ∑ j, κ x i j • g n j x
  change MemLp K' 2 volume ∧ MemLp (G n) 2 volume ∧
    lpNorm K' 2 volume ≤ (∑ i, ∑ j, C i j) * (2 : ℝ) ^ (-(gamma + s - 1) * (n : ℝ)) *
      Real.sqrt (1 + (n : ℝ)) ∧
    lpNorm (G n) 2 volume ≤ (∑ i, D i i) * (2 : ℝ) ^ ((1 - s) * (n : ℝ))
  have heq' : K' = K n := heq n
  rw [heq']
  refine ⟨(hK n).1, (hG n).1, (hK n).2.trans ?_, (hG n).2.trans ?_⟩
  · simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hbounds i j n).2.2.1
  · simp only [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (hbounds i i n).2.2.2

end SpontaneousStochasticity.Deductions.EndpointRemarks
