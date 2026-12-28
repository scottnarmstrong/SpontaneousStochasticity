module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.Trace.ZeroBoundary
import SpontaneousStochasticity.Trace.Density
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import Homogenization.HighContrast.Coupled.Stampacchia.LevelEnergy

/-! # The Green identity for smooth functions vanishing on the faces -/

public section

namespace SpontaneousStochasticity.PathResults.HeatImages

open Homogenization MeasureTheory Set Filter Sharp
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {z : Vec d} {r : ℝ} {f : Wave d}

open DivergenceFormProcess.Form

variable {Q : Set (Vec d)} {g : Vec d → ℝ}

private theorem smooth_l2 (hQ : IsOpenBoundedConvexDomain Q)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : MemLp g 2 (volume.restrict Q) :=
  (H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ (hg.of_le (by simp))).memL2

private theorem parts (hQ : IsOpenBoundedConvexDomain Q) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Q) :
    (∫ x in Q, vecDot (euclideanGradient g x) (euclideanGradient φ x)) =
      -(∫ x in Q, euclideanCoordLaplacian g x * φ x) := by
  have hpart (i : Fin d) :
      (∫ x in Q, euclideanCoordDeriv i g x * euclideanCoordDeriv i φ x) =
        -(∫ x in Q, euclideanCoordSecondDeriv i i g x * φ x) := by
    let u := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ
      ((contDiff_euclideanCoordDeriv hg i).of_le (by simp))
    exact u.hasWeakPartialDerivOn i φ hφ hc hs
  have hl (i : Fin d) : Integrable
      (fun x => euclideanCoordDeriv i g x * euclideanCoordDeriv i φ x)
      (volume.restrict Q) :=
    (smooth_l2 hQ (contDiff_euclideanCoordDeriv hg i)).integrable_mul
      (smooth_l2 hQ (contDiff_euclideanCoordDeriv hφ i))
  have hr (i : Fin d) : Integrable (fun x => euclideanCoordSecondDeriv i i g x * φ x)
      (volume.restrict Q) :=
    (smooth_l2 hQ (contDiff_euclideanCoordSecondDeriv hg i i)).integrable_mul (smooth_l2 hQ hφ)
  simp only [euclideanCoordLaplacian, Finset.sum_mul]
  change (∫ x in Q, ∑ i : Fin d, euclideanCoordDeriv i g x * euclideanCoordDeriv i φ x) = _
  rw [integral_finsetSum _ (fun i _ => hl i), integral_finsetSum _ (fun i _ => hr i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hpart i

private theorem weak (hQ : IsOpenBoundedConvexDomain Q) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {u : H1Function Q} (hu : u.grad =ᵐ[volume.restrict Q] fun x => -euclideanGradient g x)
    (a : ℝ) : IsScalarForcedWeakSolution (fun _ => a • (1 : Mat d)) Q
      (fun x => a * euclideanCoordLaplacian g x) u := by
  have hload := (smooth_l2 hQ (contDiff_euclideanCoordLaplacian hg)).const_mul a
  refine ⟨hload, ?_⟩
  have hflux (i : Fin d) : MemLp (fun x => (a • u.grad x) i) 2
      (volume.restrict Q) := (u.grad_memL2 i).const_mul a
  have hscale (x : Vec d) : matVecMul (a • (1 : Mat d)) (u.grad x) = a • u.grad x := by
    rw [smul_matVecMul, matVecMul_one]
  simp_rw [hscale]
  apply Resolvent.killed_flux_weak_of_smooth hflux hload
  intro φ hφ hc hs
  have he : (∫ x in Q, vecDot (u.grad x) (euclideanGradient φ x)) =
      -(∫ x in Q, vecDot (euclideanGradient g x) (euclideanGradient φ x)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx, vecDot_neg_left]
  simp only [vecDot_smul_left, mul_assoc]
  rw [integral_const_mul, integral_const_mul, he, parts hQ hg hφ hc hs, neg_neg]

private theorem scalar_green (hr : 0 < r) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hz : ∀ x ∈ closure (openCube z r), x ∉ openCube z r → g x = 0)
    (a : ℝ) : represents (openCube z r) a 0 0
      (fun x => a * euclideanCoordLaplacian g x) ((openCube z r).indicator (fun x => -g x)) := by
  have hQ := Trace.trace_openCube_domain z r
  let v := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ (hg.of_le (by simp))
  have hv : (-v).toFun = fun x => -g x := by rw [H1Function.neg_toFun]; rfl
  have hzero : ∀ x ∈ closure (openCube z r), x ∉ openCube z r → -g x = 0 :=
    fun x hx ho => by rw [hz x hx ho, neg_zero]
  obtain ⟨u,hu⟩ := Trace.memH10_trace_of_continuous_zero_boundary hr (-v)
    hg.continuous.neg.continuousOn hzero (Eventually.of_forall (congrFun hv))
  refine ⟨continuous_indicator ?_ hg.continuous.neg.continuousOn,
    fun _ hx => indicator_of_notMem hx _, u, ?_, ?_⟩
  · intro x hx
    exact hzero x hx.1 (by rw [← hQ.isOpen.interior_eq]; exact hx.2)
  · filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    rw [hu, hv, indicator_of_mem hx]
  · have he := h1grad_ae_eq_of_toFun_ae_eq hQ.isOpen (u := u.toH1Function)
      (v := -v) (Eventually.of_forall (congrFun hu))
    simp only [Pi.zero_apply, add_zero, zero_mul, sub_zero]
    rw [H1Function.neg_grad] at he
    exact weak hQ hg he a

/-- The zero extension of the negative function represents the Dirichlet inverse
of its scaled Laplacian, with the sign convention of Lemma 9.1. -/
theorem green (hr : 0 < r) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hz : ∀ x ∈ closure (openCube z r), x ∉ openCube z r → f x = 0)
    (a : ℝ) : greenValue (openCube z r) a 0 (fun x => (a : ℂ) * lap f x)
      ((openCube z r).indicator (fun x => -f x)) := by
  have h (L : ℂ →L[ℝ] ℝ) : represents (openCube z r) a 0 0
      (fun x => a * euclideanCoordLaplacian (L ∘ f) x)
      (fun x => L ((openCube z r).indicator (fun x => -f x) x)) := by
    have he : (fun x => L ((openCube z r).indicator (fun x => -f x) x)) =
        (openCube z r).indicator (fun x => -(L ∘ f) x) := by
      funext x
      by_cases hx : x ∈ openCube z r <;> simp [hx]
    rw [he]
    exact scalar_green hr (L.contDiff.comp hf)
      (fun x hx ho => by simp [hz x hx ho]) a
  constructor
  · simpa [lap,Function.comp_def] using h Complex.reCLM
  · simpa [lap,Function.comp_def] using h Complex.imCLM

end

end SpontaneousStochasticity.PathResults.HeatImages
