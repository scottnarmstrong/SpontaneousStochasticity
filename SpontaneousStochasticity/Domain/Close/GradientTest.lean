module

public import SpontaneousStochasticity.Interfaces.Domain
public import Homogenization.Sobolev.Foundations.CoerciveH1
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # Testing the distributional limit of viscous gradients -/

public section

namespace SpontaneousStochasticity.Domain

open Filter Function Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ}

/-- One can choose the compact cutoff for the local energy nonnegative
while retaining a neighborhood on which it is one. -/
theorem domain_exists_nonneg_cutoff (G : Opens (Vec d))
    {K : Set (Vec d)} (hK : IsCompact K) (hKG : K ⊆ (G : Set (Vec d))) :
    ∃ χ : 𝓓(G, ℝ), (∀ x, 0 ≤ χ x) ∧ K ⊆ interior {x | χ x = 1} := by
  obtain ⟨η, hη⟩ := domain_exists_supported_cutoff G hK hKG
  let f (x : Vec d) := η x * η x
  have hft : tsupport f ⊆ tsupport (⇑η) := closure_mono (support_mul_subset_left _ _)
  let χ : 𝓓(G, ℝ) :=
    ⟨f, η.contDiff.mul η.contDiff, η.hasCompactSupport.mul_right, hft.trans η.tsupport_subset⟩
  refine ⟨χ, fun x => mul_self_nonneg (η x), hη.trans (interior_mono ?_)⟩
  intro x hx
  change η x * η x = 1
  change η x = 1 at hx
  rw [hx, one_mul]

/-- Pairing the weak gradients with a fixed compact test commutes with
strong L² convergence of the primitives. The support may be in a smaller
open set than the domain of the approximants. -/
theorem domain_gradient_pairing_tendsto_weak {G U : Opens (Vec d)} (hUG : U ≤ G)
    (ψ : 𝓓(U, (EuclideanSpace ℝ (Fin d)))) (w : ℕ → H1Function (G : Set (Vec d)))
    (u : ScalarL2 (G : Set (Vec d))) (h : Tendsto (fun n => (w n).toScalarL2) atTop (𝓝 u)) :
    Tendsto (fun n => ∫ x in (G : Set (Vec d)), vecDot ((w n).grad x) (fun i => ψ x i)) atTop
      (𝓝 (-(∫ x in (U : Set (Vec d)), u x * ∑ i, fderiv ℝ (⇑ψ) x (basisVec i) i))) := by
  let p (i : Fin d) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  let g (i : Fin d) (x : Vec d) := fderiv ℝ (⇑ψ) x (basisVec i) i
  have he (x : Vec d) (i : Fin d) :
      fderiv ℝ (fun y => ψ y i) x (basisVec i) = g i x := by
    have H := (p i).hasFDerivAt.comp x ((ψ.contDiff.differentiable (by simp) x).hasFDerivAt)
    exact congrFun (congrArg DFunLike.coe H.fderiv) (basisVec i)
  have hc (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ x i) :=
    (p i).contDiff.comp ψ.contDiff
  have hs (i : Fin d) : tsupport (fun x => ψ x i) ⊆ tsupport (⇑ψ) :=
    tsupport_comp_subset (g := p i) (map_zero _) _
  have hpc (i : Fin d) : HasCompactSupport (fun x => ψ x i) :=
    ψ.hasCompactSupport.comp_left (g := p i) (map_zero (p i))
  have hi (i : Fin d) : MemLp (g i) 2 (volume.restrict (G : Set (Vec d))) := by
    change MemLp (fun x => g i x) 2 (volume.restrict (G : Set (Vec d)))
    simp_rw [← he]
    have hcont : Continuous (fun x => fderiv ℝ (fun y => ψ y i) x (basisVec i)) :=
      ((hc i).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.memLp_of_hasCompactSupport ((hpc i).fderiv_apply ℝ (basisVec i))
  have hGi (i : Fin d) : MemLp (fun x => ψ x i) 2 (volume.restrict (G : Set (Vec d))) :=
    (hc i).continuous.memLp_of_hasCompactSupport (hpc i)
  have hsum : MemLp (fun x => ∑ i, g i x) 2 (volume.restrict (G : Set (Vec d))) := by
    convert memLp_finsetSum' Finset.univ (fun i _ => hi i) using 1
    funext x
    exact (Finset.sum_apply x Finset.univ g).symm
  have ht := (Current.current_potential_pairing_tendsto hsum h).neg
  have htest (n : ℕ) :
      (∫ x in (G : Set (Vec d)), (w n) x * ∑ i, g i x) =
        -(∫ x in (G : Set (Vec d)), vecDot ((w n).grad x) (fun i => ψ x i)) := by
    have hp (i : Fin d) := (w n).hasWeakGradient i (fun x => ψ x i) (hc i) (hpc i)
      ((hs i).trans (ψ.tsupport_subset.trans hUG))
    simp only [he, vecDot, Finset.mul_sum] at hp ⊢
    rw [integral_finsetSum _ (f := fun i x => (w n) x * g i x)
        (fun i _ => (w n).memL2.integrable_mul (hi i)),
      integral_finsetSum _ (f := fun i x => (w n).grad x i * ψ x i)
        (fun i _ => ((w n).gradMemL2 i).integrable_mul (hGi i))]
    simp only [hp, Finset.sum_neg_distrib]
  have hU (x : Vec d) (hx : x ∉ (U : Set (Vec d))) : u x * ∑ i, g i x = 0 := by
    have hzero (i : Fin d) : g i x = 0 := by
      change fderiv ℝ (⇑ψ) x (basisVec i) i = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun H => hx (ψ.tsupport_subset H)), zero_apply]
      rfl
    simp only [hzero, Finset.sum_const_zero, mul_zero]
  have hset : (∫ x in (G : Set (Vec d)), u x * ∑ i, g i x) =
      ∫ x in (U : Set (Vec d)), u x * ∑ i, g i x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hU x (fun H => hx (hUG H))),
      setIntegral_eq_integral_of_forall_compl_eq_zero hU]
  rw [hset] at ht
  exact ht.congr (fun n => by rw [htest n, neg_neg])

end SpontaneousStochasticity.Domain
