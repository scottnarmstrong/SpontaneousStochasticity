module

public import SpontaneousStochasticity.Newton.NewtonianField
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.VectorFieldAndApex.WeakEquationHelpers

/-! # The Newtonian load in the cutoff regularity equation -/

public section

namespace SpontaneousStochasticity.Strongrate

open Homogenization MeasureTheory WithLp Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

private theorem strongrate_fderiv_eq_dot {d : ℕ} (u : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ u x v = vecDot v (euclideanGradient u x) := by
  let L := fderiv ℝ u x
  have he : v = ∑ i : Fin d, v i • basisVec i := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply, mul_ite]
  change L v = _
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, L]
  rfl

/-- On the side-three cube the Newtonian field gives the divergence lift
against all zero-trace tests, with the half-Hölder seminorm bounded by
the essential supremum of the scalar residual. -/
theorem strongrate_newton_load (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Vec d → ℝ),
      let z : Vec d := 0
      let Q := openCube z 3
      let g := fun x => ofLp (Newton.newtonField z 3 b x)
      MemLp b ∞ (volume.restrict Q) →
      Holdercut.holdercutDataSeminorm Q g ≤ ENNReal.ofReal (C * lpNorm b ∞ (volume.restrict Q)) ∧
        ∀ phi : H10Function Q,
          (∫ x in Q, vecDot (g x) (phi.toH1Function.grad x)) =
            -(∫ x in Q, b x * phi.toH1Function x) := by
  obtain ⟨C, hC, hfield⟩ := Newton.newtonian_field d hd
  refine ⟨6 * C, by positivity, ?_⟩
  intro b z Q g hb
  have hscale : (3 : ℝ) ^ (1 : ℤ) = 3 := zpow_one _
  have hh := hfield z 1 b
  simp only [hscale] at hh
  obtain ⟨hdiv, hmem, _, hholder⟩ := hh hb
  let μ := volume.restrict Q
  have hQ := Resolvent.killed_openCube_domain z 3
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  constructor
  · apply iSup_le
    intro x
    apply iSup_le
    intro hx
    apply iSup_le
    intro y
    apply iSup_le
    intro hy
    apply iSup_le
    intro hxy
    apply ENNReal.ofReal_le_ofReal
    have hdist : 0 < euclideanDist x y := by
      rw [euclideanDist_eq_norm_sub_ofVec]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr
        (fun h => hxy ((HilbertVec.continuousLinearEquivVec d).symm.injective h)))
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hdist _)).mpr
    have h := hholder (1 / 2) (by norm_num) (by norm_num) x (subset_closure hx) y (subset_closure hy)
    have hnx : ‖Newton.newtonField z 3 b x - Newton.newtonField z 3 b y‖ =
        euclideanDist (g x) (g y) := by
      rw [euclideanDist_eq_norm_sub_ofVec]
    have hxy' : ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ = euclideanDist x y := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    rw [hnx, hxy'] at h
    norm_num only [Int.cast_one, mul_one, sub_div, div_self] at h
    refine le_trans ?_ (h.trans_eq ?_)
    · exact le_mul_of_one_le_left (euclideanDist_nonneg _ _)
        (Real.one_le_rpow (by norm_num) (by norm_num))
    · ring
  · have hb2 : MemScalarL2 Q (fun x => -b x) :=
      (hb.mono_exponent le_top).neg
    have hg2 : MemVectorL2 Q g := by
      have hF : MemLp (Newton.newtonField z 3 b) 2 μ := hmem.mono_exponent le_top
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap.comp_memLp' hF
    simp_rw [← integral_neg, ← neg_mul]
    apply h10WeakEquationOn_of_contDiff_tests hQ.isOpen hg2 hb2
    intro phi hsmooth hcompact hsupp
    simpa only [strongrate_fderiv_eq_dot, neg_mul, integral_neg] using
      hdiv phi (hsmooth.of_le (by exact_mod_cast le_top)) hcompact hsupp

end SpontaneousStochasticity.Strongrate
