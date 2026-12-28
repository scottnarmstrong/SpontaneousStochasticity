module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.Localization.Restriction
import SpontaneousStochasticity.ABKHomogenization.Size
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.LocalBlock.TestProduct
import all SpontaneousStochasticity.LocalBlock.CrudeLocalization

/-! # The weighted estimate at a single fine center -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Localization

open MeasureTheory Homogenization Pairing PairingScaling LocalBlock
open Interfaces.Dirmean Interfaces.Common Algsuperdiff.Section3.Cutoff
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem test {m h : ℤ} (hh : 0 ≤ h) {B : ℝ} {χ φ : Vec d → ℝ}
    (hχ : isDirichletCellBump m B χ) (hφ : IsLocalPairingTest (m+h) (cube 0 (m+h)) φ)
    (y : Vec d) :
    let ψ := fun x => χ (x-y) * φ x
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ cube y m ∧
      pairingTestSize m ψ ≤ ENNReal.ofReal B := by
  let χy := fun x => χ (x-y)
  have hc : ContDiff ℝ 1 χy := (hχ.1.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have ht : pairingTestSize m χy ≤ ENNReal.ofReal B := by
    unfold χy
    rw [localBlock_pairingTestSize_translate m χ (hχ.1.of_le (by simp))]
    simpa only [pairingTestSize, euclideanNorm_eq_norm_ofVec] using hχ.2.2.2.2.2
  exact ⟨hc.mul hφ.1, HasCompactSupport.mul_left (f := χy) hφ.2.1,
    (tsupport_mul_subset_left (f := χy) (g := φ)).trans (localBlock_translateBump_support m B χ hχ y),
    (localBlock_pairingTestSize_mul m χy φ hc hφ.1).trans
      ((mul_le_mul' ht (localBlock_pairingTestSize_le_one (by omega : m ≤ m+h) hφ)).trans_eq
        (mul_one _))⟩

private theorem piece_algebra {ν t s B A I : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (hst : s ≤ 2 * t) (hB : 0 < B) (hA : 0 < A) {D X : ℝ≥0∞}
    (hb : ENNReal.ofReal |ν * I| ≤ ENNReal.ofReal B * ENNReal.ofReal s *
      (ENNReal.ofReal A * D) * (ENNReal.ofReal A * D) * X) :
    ENNReal.ofReal ((ν / t) * |I|) ≤ ENNReal.ofReal (2 * B * A ^ 2) * (D ^ 2 * X) := by
  have he : ν / t * |I| = t⁻¹ * |ν * I| := by
    rw [abs_mul, abs_of_pos hν, div_eq_mul_inv]
    ring
  rw [he, ENNReal.ofReal_mul (by positivity)]
  have hs : ENNReal.ofReal t⁻¹ * ENNReal.ofReal s ≤ ENNReal.ofReal 2 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ ht).mpr (by rwa [mul_comm]))
  refine (mul_le_mul_right hb _).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    sq A, ENNReal.ofReal_mul hA.le, sq D]
  exact le_trans (le_of_eq (by ac_rfl))
    (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hs (ENNReal.ofReal B)) _) _)

private theorem comparisons {s t γ R : ℝ} {h : ℤ}
    (hg : 0 < γ) (hg' : γ ≤ 1/32) (hR : 0 ≤ R) (hu : (h : ℝ) ≤ (Real.sqrt γ)⁻¹)
    (hs : 0 < s) (hr : 1/2 ≤ t/s ∧ t/s ≤ 2 * (3 : ℝ) ^ (γ * (h : ℝ))) :
    R * Real.sqrt γ * h ≤ R ∧ s ≤ 2 * t ∧ t ≤ 6 * s := by
  have hp := Real.sqrt_pos.mpr hg
  have hw : Real.sqrt γ * h ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (by rwa [one_div])
  have hw' : γ * h ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hw hp.le
    rw [← mul_assoc, Real.mul_self_sqrt hg.le, mul_one] at hh
    exact hh.trans (Real.sqrt_le_one.mpr (by linarith only [hg']))
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hw'
  rw [Real.rpow_one] at he
  refine ⟨by rw [mul_assoc]; exact mul_le_of_le_one_right hR hw, ?_, ?_⟩
  · linarith only [(le_div_iff₀ hs).mp hr.1]
  · exact (div_le_iff₀ hs).mp (hr.2.trans (by linarith only [he]))

/-- The estimate for one translated bump, simultaneous over the top data. -/
@[expose] def Piece (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (R C : ℝ) (χ : Vec d → ℝ) (y : Vec d) (ω : ShellSequence d) : Prop :=
  let t := (effectiveDiffusivity P hP (m+h) ν : ℝ)
  let K := pairingLocalCutoffField (m+h) 0 ω
  let β := R * Real.sqrt γ
  ∀ (φ : {f // IsLocalPairingTest (m+h) (cube (0 : Vec d) (m+h)) f})
    (u : LocalPairingSolution (m+h) β ν t K)
    (v : LocalPairingSolution (m+h) β ν t (pairingAdjoint K)),
    ENNReal.ofReal ((ν.1 / t) * |volumeAverage (cube y m) (fun x =>
      (χ (x-y) * φ.1 x) * vecDot (u.1.1.grad x) (v.1.1.grad x))|) ≤
      ENNReal.ofReal C * ((1 + derivativeSize hP ν m h (cube y (m+1)) ω) ^ 2 *
        localPairingRandomScore hP R m ν y ω)

/-- Proposition 5.3, Step 1. The constant for one bump depends only on
the fixed parameters and its scaled test bound. -/
theorem piece_bound (hsk : smoothSkewStmt) (hp : pairingStmt)
    (hd : 2 ≤ d) (hc : 0 < cstar) (R : ℝ) (B : ℝ) (hB : 0 < B) :
    letI : NeZero d := ⟨by omega⟩
    isCutoffPairingRegularityConstant d cstar R →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1/32 ∧
      ∀ (m h : ℤ), 0 ≤ h → ∀ χ : Vec d → ℝ, isDirichletCellBump m B χ →
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : Set.Ioi (0 : ℝ)) (y : Vec d), cube y (m+1) ⊆ cube (0 : Vec d) (m+h+1) →
        ∀ᵐ ω ∂P.toMeasure, Piece hP ν m h R C χ y ω := by
  intro hR
  obtain ⟨A, hA, hres⟩ := restrict_solution hsk hd R
  obtain ⟨_, g, _, hg, hg', hb, hpair⟩ := hp d cstar hc hd R hR
  obtain ⟨g', hg₁, _, hsize⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hc
  obtain ⟨_, _, _, _, _, hR', _⟩ := hR
  have hR₀ := zero_le_one.trans hR'
  refine ⟨2 * B * A ^ 2, min g g', by positivity, lt_min hg hg₁,
    (min_le_left _ _).trans hg', ?_⟩
  intro m h hh χ hχ γ hγ hsmall hu P hP ν y hUV
  obtain ⟨hg₀, hg₂⟩ := le_min_iff.mp hsmall
  have hβ := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg₀) hR₀).trans hb
  have hr := (hsize γ hγ hg₂ P hP (m+h) ν).2.1 m (by omega)
  rw [add_sub_cancel_left] at hr
  obtain ⟨hw, hst, hts⟩ := comparisons hγ (hg₀.trans hg') hR₀ hu
    (effectiveDiffusivity P hP m ν).2 hr
  have hfull : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hfull, (hpair γ hγ hg₀ P hP m ν y).2.2.2.2] with ω hω hscale
  intro φ u v
  have hsol := hres hP hγ ν m h hh ⟨ω, hω⟩ y hUV hts
    (mul_nonneg hR₀ (Real.sqrt_nonneg _)) hβ hw
  obtain ⟨w, F, hw', hwF, hwN⟩ := hsol false u.1.1 u.1.2 u.2
  obtain ⟨z, G, hz', hzG, hzN⟩ := hsol true v.1.1 v.1.2 v.2
  obtain ⟨ht, ht', hsupp, htest⟩ := test hh hχ φ.2 y
  have hloc := (hscale.2 w z F G _ hwF hzG ht ht' hsupp).2
  rw [hw', hz'] at hloc
  exact piece_algebra ν.2 (effectiveDiffusivity P hP (m+h) ν).2 hst hB hA
    (hloc.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' htest le_rfl) hwN) hzN) le_rfl))

end SpontaneousStochasticity.BlockExpansion.Localization
