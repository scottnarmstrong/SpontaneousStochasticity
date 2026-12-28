module

public import SpontaneousStochasticity.Deductions.Trace.Corrector
public import SpontaneousStochasticity.BlockExpansion.Matrix.Control
import all SpontaneousStochasticity.BlockExpansion.Matrix.Control
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.Section4.Provider.ExcessDecay.RecutAtoms

/-! # Interior control by oscillation for affine boundary values -/

public section

namespace SpontaneousStochasticity.Deductions.Trace

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Provider.ExcessDecay
open Interfaces.Dirmean Pairing BlockExpansion BlockExpansion.Matrix
open scoped ENNReal

variable {d : ℕ} {m : ℤ} {y : Vec d} {p : Vec d}

private theorem distance (u : H1Function (cube y m)) (l : H1Function (cube y m))
    (hl : ∀ x, l.toFun x = vecDot p x) :
    spatialL2 (cube y m) (fun x => u.toFun x - volumeAverage (cube y m) u.toFun) ≤
      2 * ENNReal.ofReal (normalizedL2On (cube y m) (fun x => u.toFun x - vecDot p x) +
        (d : ℝ) * (3 : ℝ) ^ m * vecNorm p) := by
  let Q := cube y m
  let μ := normalizedVolumeMeasureOn Q
  obtain ⟨h0,ht⟩ := cube_volume y m
  let := isProbabilityMeasure_normalizedVolumeMeasureOn h0 ht
  have hm : AEStronglyMeasurable u.toFun μ :=
    u.memL2.aestronglyMeasurable.smul_measure (volume Q)⁻¹
  have hlm : AEStronglyMeasurable l.toFun μ :=
    l.memL2.aestronglyMeasurable.smul_measure (volume Q)⁻¹
  have hb := eLpNorm_sub_volumeAverage_le_two_mul h0 ht hm (vecDot p y)
  have hc : eLpNorm (fun x => l.toFun x - vecDot p y) 2 μ ≤
      ENNReal.ofReal ((d : ℝ) * (3 : ℝ) ^ m * vecNorm p) := by
    have ha : ∀ᵐ x ∂volume.restrict Q,
        |l.toFun x - vecDot p y| ≤ (d : ℝ) * (3 : ℝ) ^ m * vecNorm p := by
      filter_upwards [ae_restrict_mem (Resolvent.killed_openCube_domain y _).isOpen.measurableSet]
        with x hx
      rw [hl]
      exact affine_bound p x y m hx
    simpa only [Pi.sub_def, measure_univ, ENNReal.one_rpow, one_mul] using
      eLpNorm_le_of_ae_bound (p := 2) (hlm.sub aestronglyMeasurable_const)
        (ha.filter_mono (Measure.ae_smul_measure_le (volume Q)⁻¹))
  have he : eLpNorm (u.toFun - l.toFun) 2 μ =
      ENNReal.ofReal (normalizedL2On Q (fun x => u.toFun x - vecDot p x)) := by
    have hf : MemLp (u.toFun - l.toFun) 2 (volume.restrict Q) := u.memL2.sub l.memL2
    have hf' : MemLp (u.toFun - l.toFun) 2 μ :=
      hf.smul_measure (by exact ENNReal.inv_ne_top.mpr h0)
    rw [← ENNReal.ofReal_toReal hf'.eLpNorm_ne_top,
      ← normalizedL2On_eq_toReal_eLpNorm_normalizedVolumeMeasureOn h0.bot_lt ht hf]
    simp only [Pi.sub_def, hl, Q]
  refine hb.trans (mul_le_mul_right ?_ _)
  have hn := vecNorm_nonneg p
  rw [ENNReal.ofReal_add (normalizedL2On_nonneg _ _) (by positivity)]
  have heq : (fun x => u.toFun x - vecDot p y) =
      (u.toFun - l.toFun) + (fun x => l.toFun x - vecDot p y) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, sub_add_sub_cancel]
  rw [heq]
  exact (eLpNorm_add_le (by norm_num)).trans
    (add_le_add he.le hc)

private theorem scale_cost {A D r t : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (ht : (3 : ℝ)^(-(m+2)) * t ≤ A * D * (1+D) * r) :
    (3 : ℝ)^(-m) * (2 * (t + d * (3 : ℝ)^(m+2) * r)) ≤
      18 * (A + d) * (1+D)^2 * r := by
  have hs : (3 : ℝ)^(-m) = 9 * (3 : ℝ)^(-(m+2)) := by
    rw [neg_add, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
    ring
  have he : A * D * (1+D) + d ≤ (A + d) * (1+D)^2 := by
    have h₁ : D * (1+D) ≤ (1+D)^2 := by nlinarith
    have h₂ : 1 ≤ (1+D)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h₁ hA, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) d)]
  rw [hs, show 9 * (3 : ℝ)^(-(m+2)) * (2 * (t + d * (3 : ℝ)^(m+2) * r)) =
      18 * ((3 : ℝ)^(-(m+2)) * t + d * r) by
        rw [zpow_neg]; field_simp; ring]
  calc
    _ ≤ 18 * (A * D * (1+D) * r + d * r) := by gcongr
    _ = 18 * ((A * D * (1+D) + d) * r) := by ring
    _ ≤ 18 * ((A+d) * (1+D)^2 * r) := by gcongr
    _ = _ := by ring

/-- Proposition 5.3, Step 2. The zero-load oscillation bound with the actual
defect of the outer cube, simultaneously for every affine slope. -/
theorem pointwise (d : ℕ) [NeZero d] :
    ∃ T : ℝ, 0 < T ∧ ∀ {ζ : Vec d → ℝ} {β C M D : ℝ} {m : ℤ} {y : Vec d}
      {ν s : Set.Ioi (0 : ℝ)} {b : Bool} {ω : ShellSequence d},
      LocalBounds ζ m β ν s C M D y (coeff ν m b ω) → 0 ≤ M →
      ∀ {p : Vec d} {u : H1Function (cube y (m+2))},
      isDirichletCellPotential _ (coeff ν m b ω) p u →
      let η := AffineGroup.defect ν m (m+2) y b s ω
      Controlled m y β s (coeff ν m b ω) u (T * (M * ((1+η)*(1+η))) * vecNorm p) := by
  obtain ⟨A,hA,H⟩ := corrector_bound d
  refine ⟨18 * (A+d),by positivity,?_⟩
  intro ζ β C M D m y ν s b ω h hM p u hu η
  obtain ⟨L,hL,ha⟩ := Fixed.exists_fixed_skew_elliptic_on_openCube ν _
    (AffineGroup.signedContinuous m b ω) (AffineGroup.signedTranspose m b ω) y (m+2)
  change IsEllipticFieldOn ν.val L (cube y (m+2)) (coeff ν m b ω) at ha
  have hn : 0 ≤ η := (Affine.openCube_affine_defect_nonneg ν.2 hL ha s.2).trans_eq
    (AffineGroup.physical_defect ν m (m+2) y b s ω hL ha)
  obtain ⟨l,hl,_⟩ := hu.1
  have ht := H ν m (m+2) y b s s.2 ω p u hu
  rw [show 18 * (A+d) * (M * ((1+η)*(1+η))) * vecNorm p =
    M * (18 * (A+d) * (1+η)^2 * vecNorm p) by ring]
  apply control_of_osc h hM hu.2
  refine (mul_le_mul_right (distance u l hl) _).trans ?_
  have hp := vecNorm_nonneg p
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (scale_cost hA.le hn hp ht)

end SpontaneousStochasticity.Deductions.Trace
