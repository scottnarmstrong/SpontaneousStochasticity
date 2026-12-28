module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Oscillation.Geometry

/-! # Oscillation decrease up to the boundary for Lemma 3.6 -/

public section

namespace SpontaneousStochasticity.UniformRates

open Homogenization MeasureTheory Set
open DivergenceFormProcess.Form ZeroTraceSobolev

namespace Oscillation

private theorem signed_upper {d : ℕ} (sign : Bool) {w : Vec d → ℝ} {a b : ℝ}
    {y : Vec d} (hy : w y ∈ Icc a b) : signed sign w y ≤ endpoint sign a b := by
  cases sign
  · exact hy.2
  · exact neg_le_neg hy.1

private theorem restore_interval {d : ℕ} {μ : Measure (Vec d)} (sign : Bool)
    {w : Vec d → ℝ} {a b c F : ℝ} (hab : a ≤ b) (hc : c ≤ 1) (hF : 0 ≤ F)
    (hw : ∀ᵐ y ∂μ, w y ∈ Icc a b)
    (hi : ∀ᵐ y ∂μ, signed sign w y ≤ endpoint sign a b - c*((b-a)/2)/2) :
    ∃ a' b' : ℝ, a' ≤ b' ∧ b'-a' ≤ (1-c/4)*(b-a) + F ∧
      ∀ᵐ y ∂μ, w y ∈ Icc a' b' := by
  have h := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hab)
  cases sign
  · refine ⟨a,b-c*((b-a)/2)/2,by linarith,by linarith,?_⟩
    filter_upwards [hw,hi] with y hy hy'
    exact ⟨hy.1,hy'⟩
  · refine ⟨a+c*((b-a)/2)/2,b,by linarith,by linarith,?_⟩
    filter_upwards [hw,hi] with y hy hy'
    change -w y ≤ -a - c*((b-a)/2)/2 at hy'
    exact ⟨by linarith,hy.2⟩

end Oscillation

open Oscillation

/-- Lemma 3.6, oscillation decrease. The level energy inequality gives
a uniform contraction on the cube of one eighth the side length, with
an additive error bounded by the side length times the load bound. -/
theorem oscillation (hEnergy : levelEnergyStmt) : oscillationStmt := by
  intro d hd B hB
  obtain ⟨C,hC,hE⟩ := hEnergy d hd B hB
  obtain ⟨K,hK,hstep⟩ := level_step hd hC
  obtain ⟨c,hc,hc1,hgain⟩ := improvement hd hK
  refine ⟨1-c/4,1,⟨by linarith,by linarith⟩,one_pos,?_⟩
  intro z L hL Q k hk hsk G A hA hG u hu w x _ r hr _ a b hab hw
  rw [one_mul]
  have hw' := ae_restrict_of_ae_restrict_of_subset
    (nested x (by linarith : r/8 ≤ r)) hw
  have hF := mul_nonneg hr.le hA
  by_cases hlarge : c*((b-a)/2) ≤ r*A
  · exact ⟨a,b,hab,by linarith [mul_nonneg hc.le (sub_nonneg.mpr hab)],hw'⟩
  have hD : 0 < (b-a)/2 := pos_of_mul_pos_right (hF.trans_lt (lt_of_not_ge hlarge)) hc.le
  have hm : Measurable w :=
    (Lp.stronglyMeasurable (toL2 u)).measurable.indicator (cube_meas z L)
  obtain ⟨sign,R,S,hS,hgap,hR,hadm,hlo⟩ :=
    choose_sign hd x z hm hr a b (L := L) (fun _ hy => indicator_of_notMem hy _)
  apply restore_interval sign hab hc1 hF hw'
  refine hgain x (signed sign w) r R S _ _ (r*A) hr hS hgap hR hD ?_ hlo
    (lt_of_not_ge hlarge).le
  intro U V t s D M P hV hU hUR ht hts hH hA' hM hP
  obtain ⟨v,hv,he,hvE⟩ := hE z L hL k hk hsk G A hA hG u hu x U (hV.trans hU)
  have he' : signed sign v.toFun =ᵐ[volume.restrict (openCube x U)] signed sign w := by
    filter_upwards [he] with y hy
    change v.toFun y = w y at hy
    unfold signed
    rw [hy]
  have hta : 0 ≤ t ∨ openCube x U ⊆ Q :=
    hadm.imp (fun h => h.trans ht) (fun h => (nested x hUR).trans h)
  have hload : (U-V)*A ≤ D :=
    (mul_le_mul_of_nonneg_right (by linarith : U-V ≤ r) hA).trans hA'
  refine hstep x (signed sign w) U V hV hU v sign hv he' t s D A M P hts hA hload hM hP
    ?_ (hvE sign t hta V hV hU)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (nested x (hUR.trans hR)) hw] with y hy
  exact (signed_upper sign hy).trans hH

end SpontaneousStochasticity.UniformRates
