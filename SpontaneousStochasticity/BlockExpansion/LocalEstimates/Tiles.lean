module

public import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Oscillation
public import SpontaneousStochasticity.Holderlocal.TileGrid
import all SpontaneousStochasticity.Holderlocal.GridPatch
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.LocalBlock.HolderClosure
import SpontaneousStochasticity.Perturb.HolderCalculus
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Patching the energy and Hölder bounds two scales up -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Homogenization MeasureTheory Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Holderlocal Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay

abbrev Grid (d : ℕ) := Fin d → Fin 9

noncomputable def center (z : Vec d) (m : ℤ) (i : Grid d) :=
  holderTileCenter z (holderGridTile (m+2) i)

theorem tile_subset (z : Vec d) (m : ℤ) (i : Grid d) :
    cube (center z m i) (m+2) ⊆ cube z (m+4) ∧
    cube (center z m i) (m+3) ⊆ cube z (m+5) := by
  have h := holderTile_parent_subset z (holderGridTile (m+2) i)
  rw [show m+2+2 = m+4 by omega] at h
  refine ⟨h, ?_⟩
  have hc : center z m i ∈ cube z (m+4) := h (by
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity))
  intro x hx
  rw [cube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hx hc ⊢
  norm_num at hx hc ⊢
  linarith only [dist_triangle x (center z m i) z, hx, hc, show 0 < (3 : ℝ)^m by positivity]

theorem restrict_loaded {U V : Set (Vec d)} (hV : IsOpen V) (hs : V ⊆ U)
    {w : H1Function U} {F : Vec d → Vec d} {a : CoeffField d} {β : ℝ}
    (hw : Loaded a β w F) : Loaded a β (w.restrict hV hs) F :=
  ⟨(seminorm_mono (closure_mono hs) _ _).trans_lt hw.1,
    isDivFormWeakSolutionOn_restrict hV hs hw.2⟩

theorem spatial_restrict {E : Type*} [TopologicalSpace E] [ENorm E] (g : Vec d → E)
    {x z : Vec d} {k j : ℤ} (hj : j = k+2) (hs : cube x k ⊆ cube z j) :
    spatialL2 (cube x k) g ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * spatialL2 (cube z j) g := by
  subst j
  let c := ENNReal.ofReal (((3 : ℝ) ^ d) ^ 2)
  have he : c * (volume (cube z (k+2)))⁻¹ = (volume (cube x k))⁻¹ := by
    rw [cube, cube, Classical.volume_openCube_side _ (by positivity),
      Classical.volume_openCube_side _ (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    dsimp only [c]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow]
    field_simp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hμ : (volume (cube x k))⁻¹ • volume.restrict (cube x k) ≤
      c • ((volume (cube z (k+2)))⁻¹ • volume.restrict (cube z (k+2))) := by
    rw [smul_smul, he]
    exact _root_.smul_le_smul_left _ (Measure.restrict_mono hs le_rfl)
  have hc : c ^ ((1 / 2 : ℝ≥0∞).toReal) = ENNReal.ofReal ((3 : ℝ) ^ d) := by
    dsimp only [c]
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)]
  rw [← hc]
  exact eLpNorm_le_of_measure_le_smul hμ

private theorem grid_eq (z : Vec d) (m : ℤ) (i : Grid d) :
    holderGridOpen (m+2) z i = cube (center z m i) (m+1) := by
  unfold holderGridOpen
  rw [show m+2-1 = m+1 by omega]
  rfl

private theorem energy_tiles (z : Vec d) (m : ℤ) (ν s : ℝ) (g : Vec d → Vec d)
    (hg : AEStronglyMeasurable (HilbertVec.ofVec ∘ g) (volume.restrict (cube z (m+3)))) :
    energy ν s (cube z (m+3)) g ≤
      ∑ i : Grid d, energy ν s (cube (center z m i) (m+1)) g := by
  let Q := cube z (m+3)
  let V := fun i => cube (center z m i) (m+1)
  let μ := (volume Q)⁻¹ • volume.restrict Q
  let f := HilbertVec.ofVec ∘ g
  let t (i : Grid d) := (V i).indicator (fun x => ‖f x‖)
  have hc : ∀ᵐ x ∂μ, ∃ i, x ∈ V i := by
    refine Measure.ae_smul_measure ?_ _
    have hh := ae_mem_grid_tile (m := m+2) (z := z)
    simp only [grid_eq, show m+2+1 = m+3 by omega] at hh
    exact hh
  have h : eLpNorm f 2 μ ≤ eLpNorm (∑ i, t i) 2 μ := by
    refine eLpNorm_mono_ae_real (hg.smul_measure _) ?_
    filter_upwards [hc] with x hx
    obtain ⟨i, hi⟩ := hx
    rw [Finset.sum_apply]
    exact (show ‖f x‖ = t i x from (Set.indicator_of_mem hi (fun y => ‖f y‖)).symm).le.trans
      (Finset.single_le_sum (f := fun j => t j x)
        (fun j _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _) (Finset.mem_univ _))
  simp only [energy, spatialL2, ← Finset.mul_sum]
  refine mul_le_mul' le_rfl ((h.trans (eLpNorm_sum_le one_le_two)).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : MeasurableSet (V i) := (cube_open _ _).measurableSet
  have hv : volume (V i) ≤ volume Q := by
    dsimp only [V, Q, cube]
    rw [Classical.volume_openCube_side _ (by positivity), Classical.volume_openCube_side _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) _)
  have hμ : μ.restrict (V i) ≤ (volume (V i))⁻¹ • volume.restrict (V i) := by
    dsimp only [μ]
    rw [Measure.restrict_smul]
    apply Measure.le_iff.mpr
    intro W hW
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr hv)
      (Measure.restrict_mono Set.Subset.rfl Measure.restrict_le_self W)
  unfold t
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hi, eLpNorm_norm _
    ((hg.smul_measure _).mono_measure Measure.restrict_le_self)]
  exact eLpNorm_mono_measure _ hμ

private theorem tile_pointwise {V : Set (Vec d)} {f : Vec d → ℝ} {α A : ℝ} {T : ℝ≥0∞}
    (hc : ContinuousOn f (closure V)) (ha : 0 < α) (hA : 0 < A) (ht : T < ∞)
    (hf : ENNReal.ofReal A * pairingHolderSeminormOn V α f ≤ T) :
    ∀ x ∈ closure V, ∀ y ∈ closure V,
      |f x - f y| ≤ T.toReal / A * euclideanDist x y ^ α := by
  have hp := ENNReal.ofReal_pos.mpr hA
  have hn : pairingHolderSeminormOn V α f < ∞ := by
    by_contra! hh
    rw [top_le_iff.mp hh, ENNReal.mul_top hp.ne'] at hf
    exact ht.not_ge hf
  have hb : (pairingHolderSeminormOn V α f).toReal ≤ T.toReal / A := by
    have hh := ENNReal.toReal_mono ht.ne hf
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le, mul_comm] at hh
    exact (le_div_iff₀ hA).mpr hh
  have hl := LocalBlock.localBlock_holderSeminorm_closure α ha f hc hn
  intro x hx y hy
  rw [← Real.norm_eq_abs]
  exact (Perturb.perturb_pair_norm_le (hl.trans_lt hn) hx hy).trans
    (mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono hn.ne hl).trans hb)
      (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))

noncomputable def patchConstant (d : ℕ) :=
  (Fintype.card (Grid d) : ℝ) + ((8 * (d : ℝ) + 1) + 1)

theorem one_le_patch (d : ℕ) : 1 ≤ patchConstant d := by
  unfold patchConstant
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) (Fintype.card (Grid d))]

/-- Patching the closed-tile Hölder representatives uses the Sobolev trace
on shared faces. The interiors suffice for the energy estimate. -/
theorem patch (m : ℤ) (z : Vec d) {β ν s : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (u : H1Function (cube z (m+5))) (F : Vec d → Vec d) (B : ℝ≥0∞)
    (hl : loadSize m β s (cube z (m+3)) F ≤ B)
    (ht : ∀ i : Grid d, ∃ T : ℝ≥0∞, T < ∞ ∧ T ≤ B ∧
      InteriorBound m β ν s (cube (center z m i) (m+1)) u F T) :
    InteriorBound m β ν s (cube z (m+3)) u F (ENNReal.ofReal (patchConstant d) * B) := by
  classical
  choose T hfin hb htile using ht
  obtain ⟨j, hj⟩ := Finite.ciSup_mem T
  have hle (i) : T i ≤ T j := hj.symm ▸ le_iSup T i
  let V := fun i => cube (center z m i) (m+1)
  let A := (3 : ℝ) ^ (-β * (m : ℝ))
  have hA : 0 < A := by unfold A; positivity
  unfold InteriorBound at htile
  choose f hc he hf using htile
  have hpot (i : Grid d) :
      ENNReal.ofReal A * pairingHolderSeminormOn (V i) (1-β) (f i) ≤ T j :=
    (le_add_right le_rfl).trans ((le_add_left le_rfl).trans ((hf i).trans (hle i)))
  have hp (i : Grid d) := tile_pointwise (hc i) (by linarith : 0 < 1-β) hA (hfin j) (hpot i)
  let w := u.restrict (cube_open z (m+2+2)) (cube_mono z (by omega))
  obtain ⟨v, hv, _, hvp⟩ := holderlocal_patch_closed_tiles (m := m+2) (z := z) w f
    (fun i => by rw [grid_eq]; exact hc i) (fun i => by rw [grid_eq]; exact he i)
    (by linarith : 3/4 ≤ 1-β) (by linarith) (div_nonneg ENNReal.toReal_nonneg hA.le)
    (fun i => by rw [grid_eq]; exact hp i)
  rw [show m+2+1 = m+3 by omega] at hv hvp
  let N := 8 * (d : ℝ) + 1
  have hN : 0 ≤ N := by unfold N; positivity
  obtain ⟨g, hg, heg, hpg⟩ := close_bound (cube_open z (m+3)).measurableSet hv
    (by linarith : 0 < 1-β) hA (mul_nonneg hN (T j).toReal_nonneg) (fun x hx y hy =>
      (mul_le_mul_of_nonneg_left (hvp x hx y hy) hA.le).trans_eq (by
        dsimp only [N]; field_simp))
  have hpg' : ENNReal.ofReal A * pairingHolderSeminormOn (cube z (m+3)) (1-β) g ≤
      ENNReal.ofReal N * B := by
    rw [ENNReal.ofReal_mul hN, ENNReal.ofReal_toReal (hfin j).ne] at hpg
    exact hpg.trans (mul_le_mul' le_rfl (hb j))
  refine ⟨g, hg, heg, ?_⟩
  have hmeas : AEStronglyMeasurable (HilbertVec.ofVec ∘ u.grad)
      (volume.restrict (cube z (m+3))) :=
    ((HilbertVec.ofVecL d).comp_memLp' u.grad_memVectorL2).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (cube_mono z (by omega)) le_rfl)
  rw [patchConstant, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one, add_mul, add_mul,
    one_mul, ENNReal.ofReal_natCast]
  refine add_le_add ((energy_tiles z m ν s u.grad hmeas).trans ?_) (add_le_add hpg' hl)
  calc
    _ ≤ ∑ _i : Grid d, B := Finset.sum_le_sum fun i _ =>
      (le_add_right le_rfl).trans ((hf i).trans (hb i))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
