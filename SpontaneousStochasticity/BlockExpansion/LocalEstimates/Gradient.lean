module

public import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Tiles
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # From oscillation to the mollified-gradient estimates of Lemma 4.13 -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Homogenization MeasureTheory Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section4.Support

noncomputable def source (ζ : Vec d → ℝ) (m : ℤ) (β ν s D : ℝ) (z : Vec d)
    (i : ℤ) (g F : Vec d → Vec d) :=
  spatialL2 (cube z (m+(i+1))) (smooth ζ m g) +
    ENNReal.ofReal D * energy ν s (cube z (m+(i+2))) g +
      loadSize m β s (cube z (m+(i+2))) F

theorem increase {U V : Set (Vec d)} {w : H1Function U} {m : ℤ} {β ν s : ℝ}
    {F : Vec d → Vec d} {A B : ℝ≥0∞}
    (h : InteriorBound m β ν s V w F A) (hle : A ≤ B) :
    InteriorBound m β ν s V w F B := by
  obtain ⟨v,hv,he,hb⟩ := h
  exact ⟨v,hv,he,hb.trans hle⟩

private theorem finite_osc (m : ℤ) (z : Vec d) (k : ℤ) (w : H1Function (cube z k)) :
    osc m (cube z k) w.toFun < ∞ := by
  have hv := Classical.volume_openCube_side z (by positivity : 0 < (3 : ℝ) ^ k)
  let : IsFiniteMeasure (volume.restrict (cube z k)) :=
    isFiniteMeasure_restrict.mpr (hv.trans_ne ENNReal.ofReal_ne_top)
  have hp : (volume (cube z k))⁻¹ ≠ ∞ := by rw [cube, hv]; simp [show 0 < ((3 : ℝ)^k)^d by positivity]
  have hw : MemLp w.toFun 2 (volume.restrict (cube z k)) := w.memL2
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (((hw.sub (memLp_const (volumeAverage (cube z k) w.toFun))).smul_measure hp).eLpNorm_lt_top)

private theorem source_algebra {C D : ℝ} (hc : 0 < C) (S E L : ℝ≥0∞) :
    ENNReal.ofReal C * (S + (E + ENNReal.ofReal (1+D^2) * L)) + L ≤
    ENNReal.ofReal ((C+1)*(1+D^2)) * (S + E + L) := by
  have ht : 1 ≤ ENNReal.ofReal (1+D^2) := ENNReal.one_le_ofReal.mpr (by nlinarith)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hc.le (by norm_num),
    ENNReal.ofReal_one, mul_assoc, add_mul, one_mul, mul_add (ENNReal.ofReal (1+D^2)),
    ← add_assoc S]
  refine add_le_add (mul_le_mul' le_rfl (add_le_add (le_mul_of_one_le_left zero_le ht) le_rfl))
    ((le_mul_of_one_le_left zero_le ht).trans (le_add_left le_rfl))

noncomputable def firstFactor (A C D : ℝ) := A * ((C+1)*(1+D^2))

/-- The order-one estimate has a finite bound even when the spatial
norm of the mollification has not yet been shown finite. -/
theorem first_gradient {ζ : Vec d → ℝ} {m : ℤ} {β ν s A C D : ℝ} {z : Vec d}
    {a : CoeffField d} (hA : 1 ≤ A) (hC : 0 < C) (u : H1Function (cube z (m+3)))
    (F : Vec d → Vec d) (hu : Loaded a β u F)
    (ho : InteriorBound m β ν s (cube z (m+1)) u F (ENNReal.ofReal A *
      (osc m (cube z (m+2)) u.toFun + loadSize m β s (cube z (m+2)) F)))
    (hr : osc m (cube z (m+2)) u.toFun ≤ ENNReal.ofReal C *
      (spatialL2 (cube z (m+2)) (smooth ζ m u.grad) +
      (ENNReal.ofReal D * energy ν s (cube z (m+3)) u.grad +
        ENNReal.ofReal (1+D^2) * loadSize m β s (cube z (m+3)) F))) :
    ∃ T : ℝ≥0∞, T < ∞ ∧ T ≤ ENNReal.ofReal (firstFactor A C D) *
      source ζ m β ν s D z 1 u.grad F ∧ InteriorBound m β ν s (cube z (m+1)) u F T := by
  have hs := cube_mono z (by omega : m+2 ≤ m+3)
  refine ⟨_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨finite_osc m z _ (u.restrict (cube_open z _) hs),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((seminorm_mono (hs.trans subset_closure) _ _).trans_lt hu.1)⟩), ?_, ho⟩
  rw [firstFactor, ENNReal.ofReal_mul (zero_le_one.trans hA), mul_assoc]
  exact mul_le_mul' le_rfl ((add_le_add hr (load_mono hs m β s F)).trans
    (source_algebra hC _ _ _))

theorem source_tile (ζ : Vec d → ℝ) (m : ℤ) (β ν s D : ℝ) (z : Vec d)
    (g F : Vec d → Vec d) (i : Grid d) :
    source ζ m β ν s D (center z m i) 1 g F ≤
      ENNReal.ofReal ((3 : ℝ)^d) * source ζ m β ν s D z 3 g F := by
  obtain ⟨h₁,h₂⟩ := tile_subset z m i
  have h := spatial_restrict (HilbertVec.ofVec ∘ g) (show m+5 = m+3+2 by omega) h₂
  have ht : 1 ≤ ENNReal.ofReal ((3 : ℝ)^d) :=
    ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))
  unfold source
  rw [mul_add, mul_add]
  refine add_le_add (add_le_add (spatial_restrict _ (by omega) h₁) ?_)
    ((load_mono h₂ m β s F).trans (le_mul_of_one_le_left zero_le ht))
  unfold energy
  rw [mul_left_comm (ENNReal.ofReal ((3 : ℝ)^d)), mul_left_comm (ENNReal.ofReal ((3 : ℝ)^d))]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h)

noncomputable def fullFactor (d : ℕ) (A C D : ℝ) :=
  patchConstant d * (firstFactor A C D * (3 : ℝ)^d)

theorem factor_le (d : ℕ) {A C D : ℝ} (ha : 1 ≤ A) (hc : 0 < C) :
    A ≤ firstFactor A C D ∧ firstFactor A C D ≤ fullFactor d A C D := by
  have hp : A ≤ firstFactor A C D :=
    le_mul_of_one_le_right (zero_le_one.trans ha) (one_le_mul_of_one_le_of_one_le
      (by linarith) (by nlinarith))
  have h := zero_le_one.trans (ha.trans hp)
  exact ⟨hp, (le_mul_of_one_le_right h (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := d))).trans
    (le_mul_of_one_le_left (by positivity) (one_le_patch d))⟩

/-- Apply the order-one estimate at each tile center and absorb the
volume ratios and the patching constant. -/
theorem third_gradient {ζ : Vec d → ℝ} {m : ℤ} {β ν s A C D : ℝ} {z : Vec d}
    (hA : 1 ≤ A) (hC : 0 < C) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (u : H1Function (cube z (m+5))) (F : Vec d → Vec d)
    (ht : ∀ i : Grid d, ∃ T : ℝ≥0∞, T < ∞ ∧ T ≤ ENNReal.ofReal (firstFactor A C D) *
      source ζ m β ν s D (center z m i) 1 u.grad F ∧
        InteriorBound m β ν s (cube (center z m i) (m+1)) u F T) :
    InteriorBound m β ν s (cube z (m+3)) u F (ENNReal.ofReal (fullFactor d A C D) *
      source ζ m β ν s D z 3 u.grad F) := by
  have hf : 1 ≤ firstFactor A C D := hA.trans (factor_le d hA hC).1
  have hp := zero_le_one.trans (one_le_patch d)
  have hm := zero_le_one.trans hf
  rw [fullFactor, ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hm, mul_assoc, mul_assoc]
  refine patch m z hβ hβ' u F _ ?_ ?_
  · refine (load_mono (cube_mono z (by omega : m+3 ≤ m+5)) m β s F).trans ?_
    apply le_trans _ (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hf))
    exact (le_add_left le_rfl).trans (le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))))
  · intro i
    obtain ⟨T,ht',hle,hw⟩ := ht i
    exact ⟨T,ht',hle.trans (mul_le_mul' le_rfl (source_tile ζ m β ν s D z u.grad F i)),hw⟩

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
