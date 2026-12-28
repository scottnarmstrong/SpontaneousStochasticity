module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Deductions.Rigidity.Projections
import SpontaneousStochasticity.Cellpair.OpenTelescope
import SpontaneousStochasticity.Domain.Close.LocalProjection
import SpontaneousStochasticity.Domain.Close.LocalScaleSum
import Homogenization.Sobolev.H1.BasicLemmas

/-! # The gradient test estimate at a prescribed cell scale -/

public section

namespace SpontaneousStochasticity.Deductions.Rigidity

open Cellpair CurrentResults Filter Homogenization MeasureTheory Yaglom
open scoped ENNReal Topology

private theorem scale_at_depth (d : ℕ) (M : ℕ+) (n l : ℕ) :
    cubeScaleFactor (originCube d (M : ℤ)) / (3 : ℝ) ^ ((M.val + n) + l) =
      (3 : ℝ) ^ (-(n : ℤ)) / (3 : ℝ) ^ l := by
  rw [cubeScaleFactor_originCube, zpow_natCast, pow_add _ (M.val + n), pow_add _ M.val,
    ← div_div, div_mul_eq_div_div, div_self (by positivity : (3 : ℝ) ^ M.val ≠ 0),
    one_div, zpow_neg, zpow_natCast]

/-- Proposition 2.13's cell estimate bounds smooth gradient pairings on
any union of cells. Both test norms are taken on the same union. -/
theorem cellTests : cellTestsStmt := by
  intro d hd a ha ha'
  obtain ⟨C, hC, hsum⟩ := Domain.domain_local_scale_sum ha ha'
  let H := max (d : ℝ) (Real.sqrt (d : ℝ) / Real.pi * (d : ℝ))
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hH : 0 < H := hdpos.trans_le (le_max_left ..)
  refine ⟨C * H, mul_pos (zero_lt_one.trans_le hC) hH, ?_⟩
  intro γ hg k M ν K A B hK hA hbounds Q v j n S hS U r μ ψ hψ
  let R := originCube d (M : ℤ)
  let m := M.val + n
  have hQU : (Q : Set (Vec d)) = openCubeSet R :=
    triadicCube_eq_cellpair_openCubeSet d M
  have hSR : S ⊆ descendantsAtDepth R m := hS
  have hμ : μ ≤ volume.restrict (openCubeSet R) :=
    Measure.restrict_mono (cellUnion_subset hSR) le_rfl
  have hF : MemVectorL2 (openCubeSet R) v.grad := hQU ▸ v.grad_memVectorL2
  have hψR := continuous_memLp_cell hψ.continuous R
  have hψU : MemVectorL2 U ψ := hψR.mono_measure hμ
  let p l := cubeProjectionVec R (m + l) v.grad
  let q l := cubeProjectionVec R (m + l) ψ
  have hp (l : ℕ) : MemVectorL2 U (p l) :=
    (memVectorL2_cellpair_projection R (m + l) v.grad).mono_measure hμ
  have hq (l : ℕ) : MemVectorL2 U (q l) :=
    (memVectorL2_cellpair_projection R (m + l) ψ).mono_measure hμ
  let E := A * Real.sqrt K * Real.sqrt (energyOn hg k ν v j U).toReal
  let F := A * K * (eLpNorm (⇑j.1.2) 2 μ).toReal
  let T := (d : ℝ) * (eLpNorm ψ 2 μ).toReal
  let D := (Real.sqrt (d : ℝ) / Real.pi * (d : ℝ)) * (eLpNorm (fderiv ℝ ψ) 2 μ).toReal
  have hr : 0 < r := by dsimp only [r]; positivity
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity [Real.pi_pos]
  have hproj (l : ℕ) : ‖toHilbertVectorL2OfVecField (hp l)‖ ≤
      E * (r / (3 : ℝ) ^ l) ^ (-a / 2) + F * (r / (3 : ℝ) ^ l) ^ (1 - a) := by
    obtain ⟨S', hS', hU⟩ := Domain.domain_subcell_union_refine S hSR l
    have hm : volume.restrict U = volume.restrict (⋃ T ∈ S', openCubeSet T) :=
      Measure.restrict_congr_set hU
    let h' : MemVectorL2 (⋃ T ∈ S', openCubeSet T) (p l) := by
      change MemLp (p l) 2 (volume.restrict (⋃ T ∈ S', openCubeSet T))
      rw [← hm]
      exact hp l
    have hn : ‖toHilbertVectorL2OfVecField (hp l)‖ = ‖toHilbertVectorL2OfVecField h'‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (toHilbertVectorL2OfVecField (hp l))),
        ← Real.sqrt_sq (norm_nonneg (toHilbertVectorL2OfVecField h')),
        cellpair_vector_L2_sq_eq, cellpair_vector_L2_sq_eq, hm]
    rw [hn, projection_norm_on_union hS' v.grad h']
    have hS'' : S' ⊆ cellsAt d M (n + l) := by
      unfold cellsAt
      exact Nat.add_assoc M.val n l ▸ hS'
    have hb := ((hbounds v j).2.1 (n + l) S' hS'').2.2
    have hside : (3 : ℝ) ^ (-((n + l : ℕ) : ℤ)) = r / (3 : ℝ) ^ l := by
      dsimp only [r]
      rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
        zpow_neg (3 : ℝ) (l : ℤ), zpow_natCast, div_eq_mul_inv]
    dsimp only at hb
    rw [hside, ← hm] at hb
    have henergy : energyOn hg k ν v j (⋃ T ∈ S', openCubeSet T) = energyOn hg k ν v j U := by
      unfold energyOn
      rw [hm]
    rw [henergy] at hb
    exact hb.trans_eq (by dsimp only [E, F, μ]; ring)
  have hres (l : ℕ) : ‖toHilbertVectorL2OfVecField (hψU.sub (hq l))‖ ≤
      D * (r / (3 : ℝ) ^ l) := by
    obtain ⟨S', hS', hU⟩ := Domain.domain_subcell_union_refine S hSR l
    have hm : volume.restrict U = volume.restrict (⋃ T ∈ S', openCubeSet T) :=
      Measure.restrict_congr_set hU
    let hψ' : MemVectorL2 (⋃ T ∈ S', openCubeSet T) ψ := by
      change MemLp ψ 2 (volume.restrict (⋃ T ∈ S', openCubeSet T))
      rw [← hm]
      exact hψU
    let hq' : MemVectorL2 (⋃ T ∈ S', openCubeSet T) (q l) := by
      change MemLp (q l) 2 (volume.restrict (⋃ T ∈ S', openCubeSet T))
      rw [← hm]
      exact hq l
    have hn : ‖toHilbertVectorL2OfVecField (hψU.sub (hq l))‖ =
        ‖toHilbertVectorL2OfVecField (hψ'.sub hq')‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (toHilbertVectorL2OfVecField (hψU.sub (hq l)))),
        ← Real.sqrt_sq (norm_nonneg (toHilbertVectorL2OfVecField (hψ'.sub hq'))),
        cellpair_vector_L2_sq_eq, cellpair_vector_L2_sq_eq, hm]
    have hb := projection_error_on_union hS' hψ hψ' hq'
    rw [scale_at_depth d M n l, ← hm] at hb
    exact hn.trans_le (hb.trans_eq (by dsimp only [D, μ]; ring))
  have hq0 : ‖toHilbertVectorL2OfVecField (hq 0)‖ ≤ T + r * D := by
    have he : toHilbertVectorL2OfVecField (hq 0) =
        toHilbertVectorL2OfVecField hψU - toHilbertVectorL2OfVecField (hψU.sub (hq 0)) := by
      rw [toHilbertVectorL2OfVecField_sub hψU (hq 0), sub_sub_cancel]
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (hilbert_test_norm_le hψU) ?_)
    simpa only [pow_zero, div_one, mul_comm D] using hres 0
  have hinc (l : ℕ) : ‖toHilbertVectorL2OfVecField ((hq (l + 1)).sub (hq l))‖ ≤
      2 * (r / (3 : ℝ) ^ l) * D := by
    have he : toHilbertVectorL2OfVecField ((hq (l + 1)).sub (hq l)) =
        toHilbertVectorL2OfVecField (hψU.sub (hq l)) -
          toHilbertVectorL2OfVecField (hψU.sub (hq (l + 1))) := by
      rw [toHilbertVectorL2OfVecField_sub (hq (l + 1)) (hq l),
        toHilbertVectorL2OfVecField_sub hψU (hq l),
        toHilbertVectorL2OfVecField_sub hψU (hq (l + 1))]
      abel
    have hrle : r / (3 : ℝ) ^ (l + 1) ≤ r / (3 : ℝ) ^ l := by
      rw [pow_succ, ← div_div]
      exact div_le_self (by positivity) (by norm_num)
    rw [he]
    calc
      _ ≤ D * (r / (3 : ℝ) ^ l) + D * (r / (3 : ℝ) ^ (l + 1)) :=
        (norm_sub_le _ _).trans (add_le_add (hres l) (hres (l + 1)))
      _ ≤ D * (r / (3 : ℝ) ^ l) + D * (r / (3 : ℝ) ^ l) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hrle hD)
      _ = _ := by ring
  let b := ∫ x in U, vecDot (p 0 x) (q 0 x)
  let I l := ∫ x in U, vecDot (p (l + 1) x) (q (l + 1) x - q l x)
  have ht : Tendsto (fun N => b + ∑ l ∈ Finset.range N, I l) atTop
      (𝓝 (∫ x in U, vecDot (v.grad x) (ψ x))) :=
    tendsto_cellpair_telescope_on_union R m S hSR hF hψR
  have hb : |b| ≤ (E * r ^ (-a / 2) + F * r ^ (1 - a)) * (T + r * D) := by
    refine (abs_integral_cellpair_vecDot_le (hp 0) (hq 0)).trans
      (mul_le_mul ?_ hq0 (norm_nonneg _) (by positivity))
    simpa only [pow_zero, div_one] using hproj 0
  have hi (l : ℕ) : |I l| ≤
      (E * (r / (3 : ℝ) ^ (l + 1)) ^ (-a / 2) + F * (r / (3 : ℝ) ^ (l + 1)) ^ (1 - a)) *
        (2 * (r / (3 : ℝ) ^ l) * D) :=
    (abs_integral_cellpair_vecDot_le (hp (l + 1)) ((hq (l + 1)).sub (hq l))).trans
      (mul_le_mul (hproj (l + 1)) (hinc l) (norm_nonneg _) (by positivity))
  refine (hsum r E F T D hr hE hF₀ hT hD b I _ ht hb hi).trans ?_
  have htest : T + r * D ≤ H * ((eLpNorm ψ 2 μ).toReal + r * (eLpNorm (fderiv ℝ ψ) 2 μ).toReal) := by
    rw [mul_add, mul_left_comm H r]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right ..) ENNReal.toReal_nonneg) hr.le)
  exact (mul_le_mul_of_nonneg_left htest (by positivity)).trans_eq (by dsimp only [E, F]; ring)

end SpontaneousStochasticity.Deductions.Rigidity
