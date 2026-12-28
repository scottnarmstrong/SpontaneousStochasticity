module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
public import SpontaneousStochasticity.Holderlocal.TileDepth
import all SpontaneousStochasticity.Holderlocal.EnergyBound
import SpontaneousStochasticity.Holderlocal.ClosedRepresentative
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import Algsuperdiff.Section5.Support.FieldSolutionMap
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # Oscillation control on the inner cube in Lemma 4.13 -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Homogenization MeasureTheory Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Holderlocal Algsuperdiff.Section4.Support SpontaneousStochasticity.Classical
open CoarseObservables CutoffRegularity

theorem cube_open (z : Vec d) (j : ℤ) : IsOpen (cube z j) := by
  rw [cube, openCube_eq_supBall _ (by positivity)]
  exact Metric.isOpen_ball

theorem cube_mono (z : Vec d) {i j : ℤ} (h : i ≤ j) : cube z i ⊆ cube z j := by
  simp only [cube, openCube_eq_supBall _ (by positivity : 0 < (3 : ℝ) ^ (_ : ℤ))]
  exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h) (by norm_num))

theorem seminorm_mono {E : Type*} [NormedAddCommGroup E] {V U : Set (Vec d)}
    (h : V ⊆ U) (α : ℝ) (f : Vec d → E) :
    pairingHolderSeminormOn V α f ≤ pairingHolderSeminormOn U α f := by
  unfold pairingHolderSeminormOn
  exact iSup_mono fun x => iSup_le fun hx => le_iSup_of_le (h hx)
    (iSup_mono fun y => iSup_le fun hy => le_iSup_of_le (h hy) le_rfl)

theorem load_mono {V U : Set (Vec d)} (h : V ⊆ U) (m : ℤ) (β s : ℝ) (F : Vec d → Vec d) :
    loadSize m β s V F ≤ loadSize m β s U F :=
  mul_le_mul' le_rfl (seminorm_mono h _ _)

noncomputable def osc (m : ℤ) (U : Set (Vec d)) (f : Vec d → ℝ) :=
  ENNReal.ofReal ((3 : ℝ) ^ (-m)) * spatialL2 U (fun x => f x - volumeAverage U f)

private theorem osc_le (m : ℤ) (z : Vec d) (j : ℤ) (u : H1Function (cube z j)) :
    ENNReal.ofReal ((3 : ℝ) ^ (-m) * normalizedCubeOscillation (cube z j) u.toFun) ≤
      osc m (cube z j) u.toFun := by
  have hv : volume (cube z j) = ENNReal.ofReal (((3 : ℝ) ^ j) ^ d) :=
    volume_openCube_side z (by positivity)
  have ht := hv.trans_ne ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volume.restrict (cube z j)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact ht.lt_top⟩
  have hf : MemLp u.toFun 2 (volume.restrict (cube z j)) := u.memL2
  rw [ENNReal.ofReal_mul (by positivity), normalizedCubeOscillation,
    normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn
      (f := fun x => u.toFun x - volumeAverage (cube z j) u.toFun)
      (by rw [hv]; positivity) ht (hf.sub (memLp_const (volumeAverage (cube z j) u.toFun))), normalizedVolumeMeasureOn_def]
  exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

private theorem signed_solution (hg : 0 < γ) (ω : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ))
    (m j : ℤ) (z : Vec d) (adj : Bool) (u : H1Function (cube z j)) (F : Vec d → Vec d)
    (hu : IsDivFormWeakSolutionOn (coeff ν m adj ω.1) _ u F) :
    IsDivFormWeakSolutionOn (holderlocalSignedCoeff m j z ν (!adj) ω.1) _ u F := by
  classical
  let : CompactSpace (closure (cube z j)) := isCompact_iff_compactSpace.1
    (localDepth_isCompact_closure j z)
  refine Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff
    (cube_open z j).measurableSet ?_ hu
  intro x hx
  have hh := localCutoff_eq_tsum_of_omegaReg (cube z j) hg ω m ⟨x, subset_closure hx⟩
  unfold coeff signedSkew holderlocalSignedCoeff
  rw [dite_eq_left (subset_closure hx), Blocks.retainedShellSum_apply_of_omegaReg hg ω]
  cases adj <;> simp [Blocks.retainedShellWeight, hh, cube] at *

/-- A pointwise estimate on an open cube yields a continuous representative
on the closure with the same scaled seminorm. -/
theorem close_bound {V : Set (Vec d)} (hV : MeasurableSet V) {u v : Vec d → ℝ}
    (hv : v =ᵐ[volume.restrict V] u) {α A B : ℝ} (hα : 0 < α) (hA : 0 < A) (hB : 0 ≤ B)
    (h : ∀ x ∈ V, ∀ y ∈ V, A * |v x - v y| ≤ B * euclideanDist x y ^ α) :
    ∃ w, ContinuousOn w (closure V) ∧ w =ᵐ[volume.restrict V] u ∧
      ENNReal.ofReal A * pairingHolderSeminormOn V α w ≤ ENNReal.ofReal B := by
  obtain ⟨w, hw, hc, _⟩ := exists_closed_holderlocal_representative
    (f := v) (S := V) hα (div_nonneg hB hA.le) (fun x hx y hy => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA, mul_comm]
      exact h x hx y hy)
  refine ⟨w, hc, Filter.EventuallyEq.trans (show w =ᵐ[volume.restrict V] v from (ae_restrict_mem hV).mono (fun x hx => hw hx)) hv,
    scaled_holder_potential_le hA ?_⟩
  intro x hx y hy
  rw [hw hx, hw hy]
  exact h x hx y hy

noncomputable def holderConstant (d : ℕ) (R : ℝ) :=
  (8 * (d : ℝ) + 1) * R * ((3 : ℝ) ^ d + d)

theorem holder_bound [NeZero d] (hP : ShellLaw d γ cstar P)
    (hg : 0 < γ) (ω : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ))
    (m : ℤ) (z : Vec d) {R : ℝ} (hR : 0 ≤ R) (hβ : R * Real.sqrt γ ≤ 1 / 4)
    (hfin : ∀ k : HolderTiles d m, localCutoffDepth hP ν (1 - R * Real.sqrt γ)
      R m m (holderTileCenter z k) ω.1 ≠ ⊤)
    (adj : Bool) (F : Vec d → Vec d) (u : H1Function (cube z (m + 2)))
    (hu : Loaded (coeff ν m adj ω.1) (R * Real.sqrt γ) u F) :
    let U := cube z (m + 2)
    let V := cube z (m + 1)
    let β := R * Real.sqrt γ
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    let X := (holderTileDepthFactor hP ν R m z ω.1).toReal
    ∃ w, ContinuousOn w (closure V) ∧ w =ᵐ[volume.restrict V] u.toFun ∧
      ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * pairingHolderSeminormOn V (1-β) w ≤
        ENNReal.ofReal (holderConstant d R * X) * (osc m U u.toFun + loadSize m β s U F) := by
  intro U V β s X
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  have hK := (seminorm_mono subset_closure _ _).trans_lt hu.1
  obtain ⟨v, hv, hh⟩ := holderlocal_patch_estimate hP hg ω ν m z hR hβ hfin (!adj) F u
    (signed_solution hg ω ν m _ z adj u F hu.2) hK
  let K := pairingHolderSeminormOn U (1-β) (HilbertVec.ofVec ∘ F)
  let A := (3 : ℝ) ^ (-m) * normalizedCubeOscillation U u.toFun
  let B := s⁻¹ * (3 : ℝ) ^ ((1-β) * (m : ℝ)) * K.toReal
  have hA : 0 ≤ A := by dsimp [A, normalizedCubeOscillation, normalizedL2On]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hC : 0 ≤ holderConstant d R := by unfold holderConstant; positivity
  have h₁ : 0 < 1 - β := by dsimp [β]; linarith
  refine close_bound (cube_open z _).measurableSet hv h₁ (by positivity)
    (mul_nonneg (mul_nonneg hC hX) (add_nonneg hA hB)) ?_ |>.imp fun w hw =>
      ⟨hw.1, hw.2.1, hw.2.2.trans ?_⟩
  · intro x hx y hy
    refine (hh x hx y hy).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (euclideanDist_nonneg _ _) _))
    calc
      _ = (8 * (d : ℝ) + 1) * R * X * (3 ^ d * A + d * B) := by
        dsimp only [A, B, K, X, U, β, s]; ring
      _ ≤ (8 * (d : ℝ) + 1) * R * X *
          ((3 ^ d + d : ℝ) * A + (3 ^ d + d : ℝ) * B) := by
            gcongr <;> simp [add_comm]
      _ = _ := by unfold holderConstant; ring
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hA hB]
    refine mul_le_mul' le_rfl (add_le_add (osc_le m z _ u) ?_)
    dsimp only [B, loadSize]
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

open Homogenization.Book.Ch02 in
theorem ellipticity_square [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (s : Set.Ioi (0 : ℝ)) :
    relativeCoarseEllipticity Q a (1/4) s ^ 2 ≤ relativeCoarseEllipticity Q a (1/32) s ^ 2 := by
  have hs : 0 < s.1 := s.2
  have hi := lambdaSq_finite_pos Q a (by norm_num : (0 : ℝ) < 1 / 4) (q := 1) le_rfl
  have hj := lambdaSq_finite_pos Q a (by norm_num : (0 : ℝ) < 1 / 32) (q := 1) le_rfl
  apply pow_le_pow_left₀
  · exact add_nonneg (mul_nonneg (by positivity) (LambdaSq_finite_nonneg Q a (by norm_num) le_rfl))
      (mul_nonneg hs.le (inv_nonneg.mpr hi.le))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (LambdaSq_finite_antitone Q a (by norm_num) (by norm_num) le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hi hj).mpr
      (lambdaSq_finite_mono Q a (by norm_num) (by norm_num) le_rfl)) hs.le)

theorem load_step {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 < s) (m : ℤ)
    (U : Set (Vec d)) (F : Vec d → Vec d) :
    loadSize (m+1) β s U F ≤ ENNReal.ofReal 3 * loadSize m β s U F := by
  unfold loadSize
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [mul_left_comm (3 : ℝ), Int.cast_add, Int.cast_one, mul_add, mul_one,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3), mul_comm (3 : ℝ)]
  have he : (3 : ℝ) ^ (1-β) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self 1 hβ)).trans_eq (Real.rpow_one _)
  gcongr

/-- Combine the Hölder and energy bounds with a common multiplier. -/
theorem oscillation_bound [NeZero d] (hP : ShellLaw d γ cstar P)
    (hg : 0 < γ) (ω : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ))
    (m : ℤ) (z : Vec d) {R : ℝ} (hR : 0 ≤ R) (hβ : R * Real.sqrt γ ≤ 1 / 4)
    (hfin : ∀ k : HolderTiles d m, localCutoffDepth hP ν (1 - R * Real.sqrt γ)
      R m m (holderTileCenter z k) ω.1 ≠ ⊤)
    (adj : Bool) (F : Vec d → Vec d) (u : H1Function (cube z (m + 2)))
    (hu : Loaded (coeff ν m adj ω.1) (R * Real.sqrt γ) u F)
    {C : ℝ} (hC : 0 < C) :
    let U := cube z (m + 2)
    let V := cube z (m + 1)
    let β := R * Real.sqrt γ
    let s := effectiveDiffusivity P hP m ν
    let X := (holderTileDepthFactor hP ν R m z ω.1).toReal
    let Z := relativeCoarseEllipticity (originCube d (m+2)) (centeredFamily ν m z adj ω.1)
    energy ν s V u.grad ≤ ENNReal.ofReal (C * Z (1/4) s ^ 2) *
      (osc (m+1) U u.toFun + loadSize (m+1) β s U F) →
    InteriorBound m β ν s V u F (ENNReal.ofReal
      (3*C * Z (1/32) s ^ 2 + (holderConstant d R * X + 1)) *
        (osc m U u.toFun + loadSize m β s U F)) := by
  intro U V β s X Z he
  obtain ⟨w, hw, hw', h⟩ := holder_bound hP hg ω ν m z hR hβ hfin adj F u hu
  have hX : 0 ≤ X := ENNReal.toReal_nonneg
  have hK : 0 ≤ holderConstant d R := by unfold holderConstant; positivity
  have ho : osc (m+1) U u.toFun ≤ ENNReal.ofReal 3 * osc m U u.toFun := by
    unfold osc
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : -(m+1) ≤ -m)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hl := load_step (mul_nonneg hR (Real.sqrt_nonneg γ)) s.2 m U F
  refine ⟨w, hw, hw', ?_⟩
  rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul,
    ENNReal.ofReal_add (by positivity) (by norm_num), add_mul (ENNReal.ofReal (holderConstant d R * X)),
    ENNReal.ofReal_one, one_mul]
  refine add_le_add (he.trans ?_) (add_le_add h
    ((load_mono (cube_mono z (by omega : m+1 ≤ m+2)) m β s F).trans (le_add_left le_rfl)))
  refine (mul_le_mul' le_rfl (add_le_add ho hl)).trans ?_
  rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [mul_comm _ (3 : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (ellipticity_square _ _ s) (by positivity)

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
