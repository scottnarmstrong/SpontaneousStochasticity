module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.Interfaces.Dirmean
import Homogenization.Geometry.ConvexDomain
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.ScalarWeakMaximumPrinciple
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms

/-! # Uniform Hölder control of solutions with affine trace -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section4.Provider.ExcessDecay

variable {m : ℤ} {y : Vec d} {β s ν C D M : ℝ} {a : CoeffField d} {ζ : Vec d → ℝ}

/-- The harmonic function has a representative of bounded pair norm on the interior cube. -/
@[expose] def Controlled (m : ℤ) (y : Vec d) (β s : ℝ) (a : CoeffField d)
    (u : H1Function (cube y (m+2))) (K : ℝ) : Prop :=
  IsDivFormWeakSolutionOn a (cube y (m+2)) u 0 ∧
  ∃ v, ContinuousOn v (closure (cube y (m+1))) ∧
    v =ᵐ[volume.restrict (cube y (m+1))] u.toFun ∧
    holderPairNorm m β s (cube y (m+1)) v 0 ≤ ENNReal.ofReal K

theorem control_of_osc (h : LocalBounds ζ m β ν s C M D y a)
    (hM : 0 ≤ M) {u : H1Function (cube y (m+2))}
    (hu : IsDivFormWeakSolutionOn a (cube y (m+2)) u 0)
    {K : ℝ} (hb : ENNReal.ofReal ((3 : ℝ) ^ (-m)) *
      spatialL2 (cube y (m+2)) (fun x => u.toFun x - volumeAverage (cube y (m+2)) u.toFun) ≤
      ENNReal.ofReal K) :
    Controlled m y β s a u (M * K) := by
  have hz (V : Set (Vec d)) :
      pairingHolderSeminormOn V (1-β) (HilbertVec.ofVec ∘ (0 : Vec d → Vec d)) = 0 := by
    simp [pairingHolderSeminormOn]
  obtain ⟨v,hv,he,hb'⟩ := h.1 u 0 ⟨by rw [hz]; exact ENNReal.zero_lt_top, hu⟩
  refine ⟨hu,v,hv,he,(le_add_left le_rfl).trans (hb'.trans ?_)⟩
  rw [loadSize, hz, mul_zero, add_zero, ENNReal.ofReal_mul hM]
  exact mul_le_mul_right hb _

theorem Controlled.bound {u : H1Function (cube y (m+2))} {K : ℝ}
    (h : Controlled m y β s a u K) (hc : ContinuousOn u.toFun (closure (cube y (m+1)))) :
    holderPairNorm m β s (cube y (m+1)) u.toFun 0 ≤ ENNReal.ofReal K := by
  obtain ⟨_,v,hv,he,hb⟩ := h
  have heq := Measure.eqOn_open_of_ae_eq he (Resolvent.killed_openCube_domain y _).isOpen
    (hv.mono subset_closure) (hc.mono subset_closure)
  suffices pairingHolderSeminormOn (cube y (m+1)) (1-β) u.toFun =
      pairingHolderSeminormOn (cube y (m+1)) (1-β) v by
    rwa [holderPairNorm, this]
  unfold pairingHolderSeminormOn
  refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun z => iSup_congr fun hz => ?_
  rw [heq hx, heq hz]

theorem cube_volume (y : Vec d) (j : ℤ) :
    volume (cube y j) ≠ 0 ∧ volume (cube y j) ≠ ⊤ := by
  rw [cube, Classical.volume_openCube_side y (by positivity)]
  exact ⟨ENNReal.ofReal_ne_zero_iff.mpr (by positivity), ENNReal.ofReal_ne_top⟩

private theorem affine_bound (p x y : Vec d) (j : ℤ) (hx : x ∈ cube y j) :
    |vecDot p x - vecDot p y| ≤ (d : ℝ) * (3 : ℝ) ^ j * vecNorm p := by
  have hn : ‖HilbertVec.ofVec p‖ = vecNorm p :=
    (sq_eq_sq₀ (norm_nonneg _) (vecNorm_nonneg _)).mp (by
      rw [HilbertVec.norm_sq_eq_vecDot, vecNorm_sq_eq_vecNormSq]; rfl)
  unfold vecDot
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi (i : Fin d) : |p i * x i - p i * y i| ≤ (3 : ℝ) ^ j * vecNorm p := by
    rw [← mul_sub, abs_mul, mul_comm]
    have h := hx i (Set.mem_univ _)
    change y i - (3 : ℝ) ^ j / 2 < x i ∧ x i < y i + (3 : ℝ) ^ j / 2 at h
    have hj : 0 < (3 : ℝ) ^ j := by positivity
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
      ((norm_le_pi_norm p i).trans ((HilbertVec.norm_le_norm_ofVec p).trans_eq hn))
      (abs_nonneg _) hj.le
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    using Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i

end SpontaneousStochasticity.BlockExpansion.Matrix
