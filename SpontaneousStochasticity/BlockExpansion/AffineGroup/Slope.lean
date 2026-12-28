module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Comparison
public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Load
import SpontaneousStochasticity.BlockExpansion.AffineGroup.Taylor
import SpontaneousStochasticity.BlockExpansion.AffineGroup.Cover

/-! # A common slope for a full group -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section3.Cutoff

/-- The constant on the slope and the Taylor term is chosen before both
widths. Only the harmonic comparison error pays for restricting the norm. -/
theorem slope (hCac : cutoffCaccioppoliStmt) (d : ℕ) (hd : 2 ≤ d) (R : ℝ) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ k l : ℤ, 2 ≤ k → 2 ≤ l → ∀ L : ℝ, 0 < L →
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P),
      0 < γ → ∀ (ν : Set.Ioi (0 : ℝ)) (m h j : ℤ), j = m+k+l → 0 ≤ h →
    ∀ β : ℝ, 0 < β → β ≤ 1/4 → β*(h : ℝ) ≤ R →
    ∀ (z : Vec d) (b : Bool) (ω : OmegaReg d γ) (r Y : ℝ),
      0 ≤ r → 1 ≤ Y → r ≤ 2*Y →
      let s := effectiveDiffusivity P hP m ν
      let t := effectiveDiffusivity P hP (m+h) ν
      let U := cube z (j+1)
      ellipticity ν m (j+1) z b s ω.val ≤ Y → defect ν m j z b s ω.val ≤ r →
      ∀ (V : Set (Vec d)), U ⊆ V →
      ∀ (f : H1Function V) (F : Vec d → Vec d),
        PairAt (coeff ν (m+h) b ω.val) (m+h) β t f F →
        holderPairNorm (m+h) β t V f.toFun F ≤ 1 →
        loadSize j β s U (recentered hP ν m h ω.val b f.toFun F z) ≤ ENNReal.ofReal (L*r) →
        ∃ p : Vec d, vecNorm p ≤ C ∧ ∀ y ∈ cube z (m+k), ∃ c : ℝ,
          (3 : ℝ)^(-m) * normalizedL2On (cube y (m+2))
            (fun x => f.toFun x - vecDot p x - c) ≤
            C * (3 : ℝ)^(-l) + B*(r*Y^3) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Cs,Ct,hs,ht,htaylor⟩ := parentTaylor d R
  refine ⟨max Cs Ct, lt_max_of_lt_left hs, ?_⟩
  intro k l hk hl L hL
  let O := 3 * (3 : ℝ)^R * d
  have hO : 0 ≤ O := by unfold O; positivity
  obtain ⟨A,hA,hcomp⟩ := compare hCac d hd O L hO hL.le
  let T := (3 : ℝ)^((1 + (d : ℝ)/2) * ((k-1+l : ℤ) : ℝ))
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T*(3*A), by positivity, ?_⟩
  intro γ cstar P hP hγ ν m h j hj hh β hb hb' hR z b ω r Y hr hY hrY
  let n := m+(k-1)+l
  have hej : j = n+1 := by unfold n; omega
  clear hj
  subst j
  intro s t U hZ hD V hUV f F hp htop hload
  let dom := Resolvent.killed_openCube_domain z ((3 : ℝ)^(n+1+1))
  let u := f.restrict dom.isOpen hUV
  let g := recentered hP ν m h ω.val b f.toFun F z
  have hn : m ≤ n := by unfold n; omega
  have he : O * (3 : ℝ)^(n+1) = 9 * (3 : ℝ)^R * d * (3 : ℝ)^n := by
    unfold O
    rw [zpow_add_one₀ (by norm_num : (3:ℝ) ≠ 0)]
    ring
  have ho : ∀ x ∈ U, |u.toFun x - volumeAverage U u.toFun| ≤ O * (3 : ℝ)^(n+1) := by
    have H := parentOscillation hn hb.le hb'
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hR) z V f.toFun F htop
    rw [show n+2 = n+1+1 by omega] at H
    let : IsFiniteMeasure (volumeMeasureOn U) := dom.isFiniteMeasure_restrict_volume
    rw [he]
    exact H hUV (u.memL2.integrable one_le_two)
  obtain ⟨hu,hg⟩ := window hP hγ ν m h hh ω b f F hb' hp z _ hUV _ hload
  obtain ⟨v,hv,hvO,herr⟩ := hcomp hP ν m (n+1) (by omega) β hb hb' z b ω.val r Y hr hY hrY
    hZ hD u g hu hg ho hload
  rw [he] at hvO
  let Q := cube z (n+1)
  let q := u.restrict (Resolvent.killed_openCube_domain z ((3 : ℝ)^(n+1))).isOpen
    (nested z (by omega : n+1 ≤ n+1+1))
  have herr' : (3:ℝ)^(-n) * normalizedL2On Q (fun x => q.toFun x - v.toFun x) ≤
      3 * (A*(r*Y^3)) := by
    have hs' : (3:ℝ)^(-n) = 3 * ((3:ℝ)^(n+1))⁻¹ := by
      rw [zpow_neg, zpow_add_one₀ (by norm_num : (3:ℝ) ≠ 0)]
      field_simp
    rw [hs', mul_assoc]
    exact mul_le_mul_of_nonneg_left herr (by norm_num)
  obtain ⟨p,hp',ha⟩ := htaylor m (k-1) l hl z (volumeAverage U u.toFun) _ q v hv hvO herr'
  refine ⟨p,hp'.trans (le_max_left _ _), ?_⟩
  intro y hy
  obtain ⟨c,hc⟩ := ha y (child_subset hk hy)
  refine ⟨c,hc.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (le_of_eq ?_))⟩
  unfold T
  ring

end SpontaneousStochasticity.BlockExpansion.AffineGroup
