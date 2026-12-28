module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Weights
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Moments

/-! # Local estimates at the scale of the cutoff -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Algsuperdiff.Section4.Support LocalEstimates
open scoped ENNReal

namespace LocalEstimates

private theorem flux_algebra {C K D : ℝ} (hc : 0 < C) (hck : C ≤ K)
    (E L : ℝ≥0∞) :
    ENNReal.ofReal C * (ENNReal.ofReal D * E + ENNReal.ofReal (1+D^2) * L) ≤
      ENNReal.ofReal (K*D) * E + ENNReal.ofReal (K*(1+D^2)) * L := by
  have hk := hc.le.trans hck
  rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_mul hk, mul_assoc, mul_assoc, ← mul_add]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hck) le_rfl

private theorem defect_at_one {d : ℕ} [NeZero d] {ν : Set.Ioi (0 : ℝ)}
    {m : ℤ} {s D : ℝ} {z : Vec d} {adj : Bool} {ω : ShellSequence d}
    (h : localDefect ν m s z adj ω ≤ D) : defect ν m (m+1) s z adj ω ≤ D :=
  (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans h)

private theorem defect_at_three {d : ℕ} [NeZero d] {ν : Set.Ioi (0 : ℝ)}
    {m : ℤ} {s D : ℝ} {z : Vec d} {adj : Bool} {ω : ShellSequence d}
    (h : localDefect ν m s z adj ω ≤ D) : defect ν m (m+3) s z adj ω ≤ D :=
  (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans h)

end LocalEstimates

/-- Lemma 4.13. One measurable multiplier and defect control both signs
and every loaded solution by oscillation, flux and mollified gradient. -/
theorem localEstimates (hfields : cutoffFieldsStmt) (hcacc : cutoffCaccioppoliStmt) :
    localEstimatesStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro R hR ζ hζ
  obtain ⟨K,hK,henergy⟩ := hcacc d hd
  obtain ⟨C,hC,hrad⟩ := radial_bounds hd hζ
  obtain ⟨A,B,g,ha,hb,hg,hg',hcap,hw⟩ := weights hfields hd hcstar hR hK
  obtain ⟨_,_,_,_,_,hr,_⟩ := hR
  let L := B * 256^2
  let H := max C (max B (fullFactor d A C L))
  have hch : C ≤ H := le_max_left _ _
  have hbh : B ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hmh : fullFactor d A C L ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨H, g, hC.trans_le hch, hg, hg', hcap, ?_⟩
  intro γ hγ hγg P hP m ν z
  obtain ⟨U,D,hU,hD,hl,hm,hn,he⟩ := hw γ hγ hγg P hP m ν z
  let M := fun ω => fullFactor d (U ω) C (D ω)
  have hbound (ω : ShellSequence d) := factor_le d (D := D ω) (hl ω).1 hC
  have hl' (ω : ShellSequence d) : 1 ≤ M ω ∧ 0 ≤ D ω :=
    ⟨(hl ω).1.trans ((hbound ω).1.trans (hbound ω).2), (hl ω).2⟩
  have hsmall : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hL : 0 ≤ L := by unfold L; positivity
  have hD' : Moment P 256 L D := moment_mono (hn 256 (by norm_num))
    (mul_le_of_le_one_right hL hsmall)
  have hM : Measurable M := by
    unfold M fullFactor firstFactor
    fun_prop
  refine ⟨M, D, hM, hD, hl', moment_mono (moment_factor hC ha hL hm hD') hmh, ?_, ?_⟩
  · intro p hp
    exact moment_mono (hn p hp) (by gcongr)
  let β := R * Real.sqrt γ
  let s := (effectiveDiffusivity P hP m ν : ℝ)
  have hr' := zero_lt_one.trans_le hr
  have hβ : 0 < β := mul_pos hr' (Real.sqrt_pos.mpr hγ)
  have hβ' : β ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγg) hr'.le).trans hcap
  filter_upwards [he] with ω hω adj
  let a := coeff ν m adj ω
  have ho (i : Locations d) (u : H1Function (cube (location z m i) (m+2)))
      (F : Vec d → Vec d) (hu : Loaded a β u F) :
      InteriorBound m β ν s (cube (location z m i) (m+1)) u F (ENNReal.ofReal (U ω) *
        (osc m (cube (location z m i) (m+2)) u.toFun +
          loadSize m β s (cube (location z m i) (m+2)) F)) := by
    let y := location z m i
    obtain ⟨hf,hu',_⟩ := hω.2 i adj
    have hc := henergy γ cstar P hP ν m (m+1) (by omega) β hβ.le hβ' y adj ω
    rw [show m+1+1 = m+2 by omega] at hc
    exact increase (oscillation_bound hP hγ ⟨ω,hω.1⟩ ν m y hr'.le hβ' hf adj F u hu hK
      (hc u F hu)) (mul_le_mul' (ENNReal.ofReal_le_ofReal hu') le_rfl)
  have hfirst (i : Locations d) (u : H1Function (cube (location z m i) (m+3)))
      (F : Vec d → Vec d) (hu : Loaded a β u F) :
      ∃ T : ℝ≥0∞, T < ∞ ∧ T ≤ ENNReal.ofReal (firstFactor (U ω) C (D ω)) *
        source ζ m β ν s (D ω) (location z m i) 1 u.grad F ∧
        InteriorBound m β ν s (cube (location z m i) (m+1)) u F T := by
    let y := location z m i
    have hu' := restrict_loaded (cube_open y (m+2)) (cube_mono y (by omega)) hu
    have hcomp := hrad hP hγ (hγg.trans hg') ⟨ω,hω.1⟩ ν m (m+3) le_rfl y adj β (D ω)
      hβ hβ' (hl ω).2 (defect_at_three (hω.2 i adj).2.2) u F hu
    exact first_gradient (hl ω).1 hC u F hu (ho i _ F hu') (hcomp.2 rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro u F hu
    exact increase (ho none u F hu) (mul_le_mul' (ENNReal.ofReal_le_ofReal
      ((hbound ω).1.trans (hbound ω).2)) le_rfl)
  · intro u F hu
    have hcomp := hrad hP hγ (hγg.trans hg') ⟨ω,hω.1⟩ ν m (m+1) (by omega) z adj β (D ω)
      hβ hβ' (hl ω).2 (defect_at_one (hω.2 none adj).2.2) u F hu
    exact (hcomp.1 rfl).trans (flux_algebra hC hch _ _)
  · rintro i (rfl | rfl) u F hu
    · obtain ⟨_,_,ht,hv⟩ := hfirst none u F hu
      exact increase hv (ht.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (hbound ω).2) le_rfl))
    · refine third_gradient (ζ := ζ) (D := D ω) (z := z) (m := m) (ν := ν) (s := s) (hl ω).1 hC hβ.le hβ' u F ?_
      intro i
      have hu' := restrict_loaded (cube_open _ _) (tile_subset z m i).2 hu
      exact hfirst (some i) (u.restrict (cube_open _ _) (tile_subset z m i).2) F hu'

end SpontaneousStochasticity.BlockExpansion
