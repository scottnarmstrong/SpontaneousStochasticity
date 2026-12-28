module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Deductions.Defects.Energy
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Domain.Close.LocalCells
import Homogenization.Sobolev.H1.BasicLemmas

/-! # The cell estimate for the actual viscous solutions -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Deductions.Defects CurrentResults CurrentResults.Defects Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G U : Opens (Vec d)}

open Cellpair Function

/-- At fixed scale all test norms can be taken on the whole space. -/
theorem local_cell_bound [NeZero d] (hd : 2 ≤ d) (hc : cellTestsStmt)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (M : ℕ+) (hW : triadicCube d M ≤ G)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (χ : 𝓓(G, ℝ)) (hχ : ∀ x, 0 ≤ χ x)
    (ψ : 𝓓(U, EVec d)) (hψ : tsupport (⇑ψ) ⊆ interior {x | χ x = 1})
    (hQ : tsupport (⇑ψ) ⊆ (triadicCube d M : Set (Vec d)))
    (T₀ T A : ℝ) :
    ∃ C X Y : ℝ, ∀ᶠ n : ℕ in atTop, ∀ ν : PosReal, ∀ K : ℝ, ∀ B : ℝ → ℝ,
      1 ≤ K → K ≤ T → 0 ≤ A → GradientBounds hg k ν M K a A B →
      ∀ (w : H1Function (G : Set (Vec d))) (J : CurrentWithDivergence (triadicCube d M)),
        (∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), J.1.1 x =
          HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (w.grad x))) →
        ‖J.1.2‖ ≤ T₀ →
      let r := (3 : ℝ) ^ (-(n : ℤ))
      let E := ∫ x in (G : Set (Vec d)), χ x * ν.1 * vecNormSq (w.grad x)
      |∫ x in (G : Set (Vec d)), vecDot (w.grad x) (fun i => ψ x i)| ≤
        C * (Real.sqrt T * r ^ (-a / 2) * Real.sqrt (2 * E) +
          T * r ^ (1 - a) * T₀) * (X + r * Y) := by
  let p := fun x => fun i => ψ x i
  have hs : ContDiff ℝ (⊤ : ℕ∞) p := by
    apply contDiff_pi.mpr
    intro i
    exact (PiLp.proj 2 (fun _ : Fin d => ℝ) i).contDiff.comp ψ.contDiff
  have hp : HasCompactSupport p := ψ.hasCompactSupport.comp_left
    (g := fun y : EVec d => fun i => y i) rfl
  have h₁ := hs.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hp
  have h₂ := (hs.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (hp.fderiv ℝ)
  obtain ⟨C, hC, htest⟩ := hc d hd a ha ha'
  refine ⟨C * A, (eLpNorm p 2 volume).toReal, (eLpNorm (fderiv ℝ p) 2 volume).toReal, ?_⟩
  rw [triadicCube_eq_cellpair_openCubeSet] at hQ
  have hcells := Domain.domain_cells_meeting_compact ψ.hasCompactSupport.isCompact
    isOpen_interior hψ hQ
  filter_upwards [(tendsto_atTop_mono (fun n => Nat.le_add_left n M.val) tendsto_id).eventually hcells] with n hn
  obtain ⟨S, hS, hinside, hcover⟩ := hn
  intro ν K B hK hT hA hb w J hJ hj r E
  have hT₀ : 0 ≤ T₀ := (norm_nonneg _).trans hj
  let N := ⋃ R ∈ S, openCubeSet R
  have hm : MeasurableSet N := (isOpen_iUnion fun R =>
    isOpen_iUnion fun _ : R ∈ S => isOpen_openCubeSet R).measurableSet
  have hN : N ⊆ (triadicCube d M : Set (Vec d)) := by
    rw [triadicCube_eq_cellpair_openCubeSet]
    intro x hx
    obtain ⟨R, hR, hx⟩ := Set.mem_iUnion₂.mp hx
    exact openCubeSet_subset_of_mem_descendantsAtDepth (hS hR) hx
  let z := w.restrict (triadicCube d M).isOpen hW
  have he := local_energy hg k M hW ν w J hJ N hm hN χ hχ
    (fun x hx => show x ∈ {y | χ y = 1} from interior_subset (hinside hx))
  have hi : (∫ x in (G : Set (Vec d)), vecDot (w.grad x) (p x)) =
      ∫ x in N, vecDot (z.grad x) (p x) := by
    rw [← integral_indicator hm, ← integral_indicator G.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards [hcover] with x hx
    by_cases h : x ∈ N
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hW (hN h))]
      rfl
    have hz : p x = 0 := by
      have hzero : ψ x = 0 := notMem_support.mp fun hs => h (hx (subset_tsupport _ hs))
      simp [p, hzero]
      rfl
    simp [h, hz, vecDot]
  have hw' : (eLpNorm (⇑J.1.2) 2 (volume.restrict N)).toReal ≤ T₀ := by
    rw [Lp.norm_def] at hj
    exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _
      (Measure.restrict_mono hN le_rfl))).trans hj
  rw [hi]
  refine (htest γ hg k M ν K A B hK hA hb z J n S hS p hs).trans ?_
  have hr : 0 < r := by unfold r; positivity
  have hT' := hK.trans hT
  have hx := ENNReal.toReal_mono h₁.eLpNorm_ne_top
    (eLpNorm_mono_measure p (Measure.restrict_le_self (μ := volume) (s := N)))
  have hy := ENNReal.toReal_mono h₂.eLpNorm_ne_top
    (eLpNorm_mono_measure (fderiv ℝ p) (Measure.restrict_le_self (μ := volume) (s := N)))
  refine mul_le_mul ?_ (add_le_add hx (mul_le_mul_of_nonneg_left hy hr.le)) (by positivity) ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hT) (by positivity))
        (Real.sqrt_le_sqrt he) (by positivity) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hT (by positivity)) hw' (by positivity) (by positivity)
  · have : 0 ≤ 2 * E := ENNReal.toReal_nonneg.trans he
    positivity

end SpontaneousStochasticity.Deductions.FellerEndpoint
