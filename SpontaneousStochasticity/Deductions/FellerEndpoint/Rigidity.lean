module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Local
import SpontaneousStochasticity.Deductions.FellerEndpoint.CellBound
import SpontaneousStochasticity.Deductions.Defects.Scales
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Domain.Close.GradientTest
import SpontaneousStochasticity.DomainTheorem.LocalFlux

/-! # Vanishing molecular energy and local constancy -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open CurrentResults Endpoint Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open Interfaces.Domain SpontaneousStochasticity.Domain Deductions.Pairing
open scoped Distributions ENNReal Topology SchwartzMap
open Set TemperedDistribution LineDeriv

variable {d : ℕ} {γ : ℝ} {U : Opens (Vec d)}

/-- The two successive limits of Lemma 10.9 force the distributional gradient
to vanish in every open set satisfying the endpoint. -/
theorem local_rigidity [NeZero d] (hd : 2 ≤ d) (hc : cellTestsStmt)
    (hstream : StreamBounds) (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum))
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    (M : ℕ+) {ν : ℕ → PosReal} (hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0))
    {f u : ScalarL2 (triadicCube d M : Set (Vec d))}
    (h : LocalApproximation hg s (triadicCube d M) ν f u)
    (a T A : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2) (hA : 0 ≤ A)
    (K : ℕ → ℝ) (B : ℝ → ℝ) (hK : ∀ i, 1 ≤ K i ∧ K i ≤ T)
    (hb : ∀ i, GradientBounds hg s (ν i) M (K i) a A B)
    (hUG : U ≤ triadicCube d M) (hu : LocalEndpoint γ U (⇑u))
    (ψ : 𝓓(U, EVec d)) :
    (∫ x in (U : Set (Vec d)), u x * ∑ i, fderiv ℝ (⇑ψ) x (basisVec i) i) = 0 := by
  let G := triadicCube d M
  have hG := CurrentResults.Defects.cube_domain d M
  have hne : (G : Set (Vec d)).Nonempty := by
    exact ⟨0, by
      change (0 : Vec d) ∈ openCube 0 ((3 : ℝ) ^ M.val)
      rw [Classical.openCube_eq_supBall _ (by positivity)]
      exact Metric.mem_ball_self (by positivity)⟩
  obtain ⟨χ, hχ, hψ⟩ := domain_exists_nonneg_cutoff U ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  let ξ : 𝓓(G, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hUG⟩
  have henergy := local_energy_zero hstream h10 hg s hG hne hν h hUG hu χ
  have htest := domain_gradient_pairing_tendsto_weak hUG ψ h.w u h.converge
  have hJ (i : ℕ) : ‖(h.J i).1.2‖ ≤ ‖f‖ + h.R := by
    have heq : (h.J i).1.2 = f - (h.w i).toScalarL2 := by
      apply Lp.ext
      filter_upwards [h.source_eq i, Lp.coeFn_sub f (h.w i).toScalarL2] with x hx hy
      exact hx.trans hy.symm
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (h.value_bound i))
  obtain ⟨C, X, Y, hbound⟩ := local_cell_bound hd hc hg s M (le_rfl : G ≤ G)
    ha ha' ξ hχ ψ hψ (ψ.tsupport_subset.trans hUG) (‖f‖ + h.R) T A
  apply neg_eq_zero.mp
  apply Deductions.Defects.successive_limits (a := a) (C := C) (T := T)
    (F := (‖f‖ + h.R) / 2) (X := X) (Y := Y) (by linarith) htest henergy
  filter_upwards [hbound] with n hn
  intro i
  have H := hn (ν i) (K i) B (hK i).1 (hK i).2 hA (hb i)
    (h.w i) (h.J i) (h.current_eq i) (hJ i)
  rw [show (ξ : Vec d → ℝ) = χ from rfl] at H
  simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using H

end SpontaneousStochasticity.Deductions.FellerEndpoint
