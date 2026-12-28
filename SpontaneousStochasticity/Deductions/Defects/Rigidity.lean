module

public import SpontaneousStochasticity.Deductions.Defects.Limits
import SpontaneousStochasticity.Deductions.Defects.Bound
import SpontaneousStochasticity.Deductions.Defects.Scales
import SpontaneousStochasticity.CurrentResults.Defects.Dyadic
import SpontaneousStochasticity.Domain.Close.GradientTest
import SpontaneousStochasticity.Domain.CutoffBounds

/-! # Vanishing local dissipation and rigidity in Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Defects

open CurrentResults CurrentResults.Defects Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G U : Opens (Vec d)}

open Cellprob Function

private theorem divergence_integrable (hUG : U ≤ G) (u : ScalarL2 (G : Set (Vec d)))
    (ψ : 𝓓(U, EVec d)) :
    IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (⇑ψ) x (basisVec i) i) (U : Set (Vec d)) := by
  let g (i : Fin d) (x : Vec d) := fderiv ℝ (⇑ψ) x (basisVec i) i
  have hm (i : Fin d) : MemLp (g i) 2 (volume.restrict (U : Set (Vec d))) := by
    let π : EVec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    have hc : Continuous (g i) :=
      π.continuous.comp ((ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hs : HasCompactSupport (g i) :=
      (ψ.hasCompactSupport.fderiv_apply ℝ (basisVec i)).comp_left (map_zero π)
    exact hc.memLp_of_hasCompactSupport hs
  have hsum : MemLp (fun x => ∑ i, g i x) 2 (volume.restrict (U : Set (Vec d))) := by
    convert memLp_finsetSum' Finset.univ (fun i _ => hm i) using 1
    funext x
    exact (Finset.sum_apply x Finset.univ g).symm
  exact ((Lp.memLp u).mono_measure (Measure.restrict_mono hUG le_rfl)).integrable_mul hsum

/-- Lemma 10.9(iv). The same bounded sequence controls every fine union of cells. -/
theorem rigidity [NeZero d] (hd : 2 ≤ d) (hc : cellTestsStmt)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ) (L : Vec d → PathLaw d)
    (hl : DefectLimits hg k L)
    (hK : GoodFactors (dyadicBudget hg k (5 * γ / 4) 1))
    (A : ℝ) (hA : 0 ≤ A) (B : ℝ → ℝ)
    (hb : ∀ i M, GradientBounds hg k (cellDyadicViscosity i) M
      ((3 : ℝ) ^ ((1 : ℝ) * M.val) * (dyadicBudget hg k (5 * γ / 4) 1 i).toReal)
      (5 * γ / 4) A B)
    (hG : Interfaces.Domain.isScalarGeneratorDomainSet G)
    {u v : ScalarL2 (G : Set (Vec d))} (hu : HasPathGeneratorValue L G u v)
    (ha : UnitApproximation (anchoredStream hg k) G u v)
    (hdiss : ∀ χ : 𝓓(G, ℝ), ∃! D : ℝ, IsLocalDissipation γ (anchoredStream hg k) u v χ D) :
    DissipationRigidity γ (anchoredStream hg k) G u v := by
  unfold DissipationRigidity
  intro U hUG hzero ψ a
  refine ⟨divergence_integrable hUG u ψ, ?_⟩
  obtain ⟨χ, hχ, hψ⟩ := Domain.domain_exists_nonneg_cutoff U ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  let ξ : 𝓓(G, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hUG⟩
  obtain ⟨M, hξ, hmin⟩ := Domain.domain_smallest_centered_cube _ ξ.hasCompactSupport
  have hW : triadicCube d M ≤ G := by
    rcases hG with rfl | ⟨m, rfl⟩
    · exact le_top
    · exact hmin m ξ.tsupport_subset
  have hQ : tsupport (⇑ψ) ⊆ (triadicCube d M : Set (Vec d)) := by
    intro x hx
    apply hξ
    apply subset_tsupport
    change χ x ≠ 0
    have hx' : χ x = 1 := show x ∈ {y | χ y = 1} from interior_subset (hψ hx)
    rw [hx']
    norm_num
  unfold UnitApproximation at ha
  unfold DefectLimits at hl
  obtain ⟨w, hw, hw'⟩ := ha
  obtain ⟨⟨I, hi⟩, hlim⟩ := hl
  obtain ⟨hν, ht⟩ := hlim I hi
  let ν := fun n => cellDyadicViscosity (I n)
  obtain ⟨_, D, hD, _, he, _⟩ := ht G hG u v hu w (fun r => (hw' r).1) ξ hχ
  obtain ⟨_, _, hun⟩ := hdiss ξ
  have heq := (hun D hD).trans (hun 0 (hzero ξ χ.tsupport_subset hχ)).symm
  rw [heq] at he
  let T := (3 : ℝ) ^ ((1 : ℝ) * M.val) * (⨆ i, dyadicBudget hg k (5 * γ / 4) 1 (I i)).toReal
  have hpos : 0 < 5 * γ / 4 := by linarith [hg.1]
  have hhalf : 5 * γ / 4 ≤ 1 / 2 := by linarith [hg.2]
  obtain ⟨C, X, Y, hbound⟩ := cell_bound hd hc hg k M hW hpos hhalf ξ hχ ψ hψ hQ (u - v) T A
  have hwlim := Domain.domain_gradient_pairing_tendsto_weak hUG ψ (fun n => w (ν n)) u (hw.comp hν)
  apply neg_eq_zero.mp
  apply successive_limits (C := C) (T := T) (X := X) (Y := Y) (F := ‖u - v‖)
    (a := 5 * γ / 4) (by linarith) hwlim he
  filter_upwards [hbound] with n hn
  intro i
  have h1 := ENNReal.toReal_mono (hK.1 (I i)).2.ne (hK.1 (I i)).1
  rw [ENNReal.toReal_one] at h1
  have h3 : 1 ≤ (3 : ℝ) ^ ((1 : ℝ) * M.val) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hlo := one_le_mul_of_one_le_of_one_le h3 h1
  have hhi := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hi.2.ne
    (le_iSup (fun n => dyadicBudget hg k (5 * γ / 4) 1 (I n)) i)) (by positivity :
      0 ≤ (3 : ℝ) ^ ((1 : ℝ) * M.val))
  exact hn (ν i) _ B hlo hhi hA (hb (I i) M) (w (ν i)) (hw' _).1
    (hw' _).2.1 (hw' _).2.2.1

end SpontaneousStochasticity.Deductions.Defects
