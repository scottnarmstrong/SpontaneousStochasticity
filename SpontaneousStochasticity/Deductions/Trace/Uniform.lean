module

public import SpontaneousStochasticity.Deductions.Trace.Oscillation
public import SpontaneousStochasticity.BlockExpansion.Matrix.Moments
import SpontaneousStochasticity.Fixed.PhysicalCarrier

/-! # A common multiplier for the two affine boundary problems -/

public section

namespace SpontaneousStochasticity.Deductions.Trace

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Interfaces.Common BlockExpansion BlockExpansion.Matrix

private theorem nonnegative [NeZero d] (ν s : Set.Ioi (0 : ℝ)) (m : ℤ)
    (y : Vec d) (b : Bool) (ω : ShellSequence d) :
    0 ≤ AffineGroup.defect ν m (m+2) y b s ω := by
  obtain ⟨L,hL,ha⟩ := Fixed.exists_fixed_skew_elliptic_on_openCube ν _
    (AffineGroup.signedContinuous m b ω) (AffineGroup.signedTranspose m b ω) y (m+2)
  change IsEllipticFieldOn ν.val L (cube y (m+2)) (coeff ν m b ω) at ha
  exact (Affine.openCube_affine_defect_nonneg ν.2 hL ha s.2).trans_eq
    (AffineGroup.physical_defect ν m (m+2) y b s ω hL ha)

private theorem factor_le {T M a c r : ℝ} (ht : 0 ≤ T) (hm : 0 ≤ M) (ha : 0 ≤ a)
    (hac : a ≤ c) (hr : 0 ≤ r) :
    T * (M * (a*a)) * r ≤ T * (M * (c*c)) * r := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_self_le_mul_self ha hac) hm) ht) hr

/-- Proposition 5.3, Step 2. One multiplier with bounded sixteenth moment
controls both signs and arbitrary slopes. -/
theorem uniform (hf : cutoffFieldsStmt) (hl : localEstimatesStmt) (hd : 2 ≤ d) (hc : 0 < cstar)
    {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    letI : NeZero d := ⟨by omega⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ δ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (y : Vec d),
    ∃ K : ShellSequence d → ℝ, Bound P 16 C K ∧
      ∀ᵐ ω ∂P.toMeasure, ∀ b p (u : H1Function (cube y (m+2))),
        isDirichletCellPotential _ (coeff ν m b ω) p u →
        Controlled m y (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν)
          (coeff ν m b ω) u (K ω * vecNorm p) := by
  let : NeZero d := ⟨by omega⟩
  intro R hR
  obtain ⟨C,δ,hC,hδ,_,_,H⟩ := hl d cstar hc hd R hR ζ hζ
  obtain ⟨F,ε,hF,hε,hε',G⟩ := hf d cstar hc hd
  obtain ⟨T,hT,ht⟩ := pointwise d
  let A := F * 3^(d*2) * 64^2
  let B := 1 + A + A
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨T * (C * (B * B)),min δ ε,by positivity,lt_min hδ hε,?_⟩
  intro γ hγ hsmall P hP ν m y
  obtain ⟨M,D,_,_,hMD,hM,_,hb⟩ := H γ hγ (le_min_iff.mp hsmall).1 P hP m ν y
  have hm : Bound P 64 C M := ⟨hC.le,fun ω => zero_le_one.trans (hMD ω).1,
    by simpa only [Moment, ENNReal.ofReal_ofNat] using hM⟩
  let s := effectiveDiffusivity P hP m ν
  let Z := fun b => AffineGroup.defect ν m (m+2) y b s
  have hz (b : Bool) : Bound P 64 A (Z b) := by
    have hg := ((G γ hγ (le_min_iff.mp hsmall).2 P hP m ν y 64 (by norm_num) b).2.2 2).2
    rw [Nat.cast_ofNat, Moment, ENNReal.ofReal_ofNat] at hg
    have hγ' : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr
      (((le_min_iff.mp hsmall).2.trans hε').trans (by norm_num))
    exact ⟨hA.le,nonnegative ν s m y b,hg.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hA.le hγ'))⟩
  have hx := ((Bound.one P (by norm_num : (64 : ℝ≥0∞) ≠ 0)).add (hz false)
    (by norm_num)).add (hz true) (by norm_num)
  have hy := hx.mul hx 32 (by norm_num) (by norm_num)
  have hk := ((hm.lower (by norm_num : (32 : ℝ≥0∞) ≤ 64)).mul hy 16
    (by norm_num) (by norm_num)).scale hT.le
  refine ⟨_,hk,?_⟩
  filter_upwards [hb] with ω hω b p u hu
  have hle : 1 + Z b ω ≤ 1 + Z false ω + Z true ω := by
    cases b
    · exact le_add_of_nonneg_right ((hz true).nn ω)
    · exact add_le_add_left (le_add_of_nonneg_right ((hz false).nn ω)) _
  have hp := vecNorm_nonneg p
  have hM' := hm.nn ω
  have hz' := (hz b).nn ω
  obtain ⟨hw,v,hv,he,hv'⟩ := ht (hω b) hM' hu
  refine ⟨hw,v,hv,he,hv'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  change T * (M ω * ((1 + Z b ω) * (1 + Z b ω))) * vecNorm p ≤ _
  exact factor_le hT.le hM' (add_nonneg zero_le_one hz') hle hp

end SpontaneousStochasticity.Deductions.Trace
