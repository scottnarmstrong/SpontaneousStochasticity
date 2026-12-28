module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
import SpontaneousStochasticity.BlockExpansion.FourthMoment.Sums
import SpontaneousStochasticity.BlockExpansion.FourthMoment.Interpolation
import SpontaneousStochasticity.BlockExpansion.FourthMoment.Parameters

/-! # The fourth moment of the local pairing across a block -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Pairing Interfaces.Common Interfaces.Contract
open scoped ENNReal

namespace FourthMoment

private theorem grid_of_cover {d : ℕ} {m h k l : ℤ} {T S : Finset (Vec d)}
    {G : Vec d → Finset (Vec d)} (hc : GroupCover m h k l T S G) :
    ∀ y ∈ S, OnGrid (m-1) y := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := (hc.2.2.2.1 y).mp hy
  exact (((hc.2.1 x hx).1.2 y).mp hyx).1

/-- The crude localization estimate gives a bound by a fixed multiple of
the old fourth norm plus a fluctuation. Its constant can also dominate
the fixed coefficient in the first moment estimate. -/
private theorem score_fluctuation (hloc : localizationStmt) (hsums : localSumsStmt)
    (hshell : shellMomentsStmt) (hpair : pairingStmt)
    {d : ℕ} {cstar : ℝ} (hcstar : 0 < cstar) (hd : 2 ≤ d) [NeZero d]
    {R : ℝ} (hR : isCutoffPairingRegularityConstant d cstar R) (F : ℝ) :
    ∃ C g : ℝ, F ≤ C ∧ 0 < g ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ g →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m h k : ℤ), 2 ≤ k → k+k+2 ≤ h → (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      let X := localPairingRandomScore hP R (m+h) ν 0
      let ρ := fun j => localPairingFourthMoment hP R j ν
      ρ m < ∞ ∧ ρ (m+h) < ∞ ∧ Measurable X ∧ eLpNorm X 4 P.toMeasure = ρ (m+h) ∧
      ∃ W : ShellSequence d → ℝ≥0∞,
        eLpNorm W 4 P.toMeasure ≤
          ENNReal.ofReal (C * ((3 : ℝ) ^ (-(d : ℝ) * h / 2) + Real.sqrt γ) * (ρ m).toReal) ∧
        ∀ᵐ ω ∂P.toMeasure, X ω ≤ ENNReal.ofReal (C * (ρ m).toReal) + W ω := by
  obtain ⟨A, ga, ha, hga, hga', loc⟩ := hloc d cstar hcstar hd R hR
  obtain ⟨L, hl, sums⟩ := hsums d hd
  obtain ⟨K, gb, hK, hgb, _, shell⟩ := hshell d cstar hd hcstar
  obtain ⟨_, gp, _, hgp, _, _, pair⟩ := hpair d cstar hcstar hd R hR
  let B := 4 * K + 8 * K ^ 2
  have hb : 0 < B := by unfold B; positivity
  let D := A * (3 : ℝ) ^ (d * 2)
  let C := max F (max D (max (D * L) (D * B)))
  have hc : D ≤ C := le_max_of_le_right (le_max_left _ _)
  have hc' : max (D * L) (D * B) ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨C, min ga (min gb gp), le_max_left _ _, by positivity, ?_⟩
  intro γ hg hg' P hP ν m h k hk hh hwidth X ρ
  obtain ⟨hga₁, hgb₁, hgp₁⟩ := (show γ ≤ ga ∧ γ ≤ gb ∧ γ ≤ gp by
    simpa only [le_min_iff] using hg')
  have hg1 : γ ≤ 1 := hga₁.trans (hga'.trans (by norm_num))
  have hh1 : 1 ≤ h := by omega
  have hw : (h : ℝ) ≤ γ⁻¹ := hwidth.trans (inv_anti₀ hg
    (Real.le_sqrt_of_sq_le (by nlinarith only [hg, hg1])))
  obtain ⟨T, S, G, hcover, _, hcrude⟩ := loc m h k k hk hk hh
  have hp := pair γ hg hgp₁ P hP
  have hr (j : ℤ) : ρ j < ∞ :=
    (hp j ν 0).2.2.2.1.trans_lt ENNReal.ofReal_lt_top
  have hm (j : ℤ) (y : Vec d) : Measurable (localPairingRandomScore hP R j ν y) :=
    (hp j ν y).1.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  have hn (j : ℤ) (y : Vec d) :
      eLpNorm (localPairingRandomScore hP R j ν y) 4 P.toMeasure = ρ j :=
    (norm_four (hm j y)).trans (hp j ν y).2.2.1
  refine ⟨hr m, hr (m+h), hm _ _, hn _ _, ?_⟩
  let H := fun y => derivativeSize hP ν m h (cube y (m+1))
  have hu (y : Vec d) := derivativeSize_upper hP ν m h (m+1) y
  have hs := shell γ hg hgb₁ P hP ν
  have he (y : Vec d) : eLpNorm (fun ω => excess (H y ω)) 4 P.toMeasure ≤
      ENNReal.ofReal (B * Real.sqrt γ) :=
    excess_bound ((hu y).mono (Shell.restrictionSigma_le_ambient _ _) le_rfl) hK hg hg1
      (hs 4 (by norm_num) m h (m+1) hh1 hw (by omega) y).1
      (hs 8 (by norm_num) m h (m+1) hh1 hw (by omega) y).1
  obtain ⟨Z, hz, hz4, hzsum⟩ := sum_fluctuation hP S (localPairingRandomScore hP R m ν) H
    (r := (ρ m).toReal) ENNReal.toReal_nonneg hl.le (mul_nonneg hb.le (Real.sqrt_nonneg γ))
    (fun y => (hp m ν y).1)
    (fun y => (hp m ν y).2.2.2.2.mono fun _ hy => hy.1)
    (fun y => (hn m y).trans_le (ENNReal.ofReal_toReal (hr m).ne).symm.le)
    hu he (sums γ cstar P hP m S (grid_of_cover hcover) 4 (Or.inr rfl))
  refine normalize_sum hh1 hcover.2.2.2.2.2.2 hz ENNReal.toReal_nonneg ha hl hb hc
    ((le_max_left _ _).trans hc') ((le_max_right _ _).trans hc') hz4 ?_
  filter_upwards [hcrude γ hg hga₁ hwidth P hP ν, hzsum] with ω hω hω'
  exact hω.trans (mul_le_mul_right hω' _)

end FourthMoment

open FourthMoment

/-- Proposition 5.3. For every starting scale and every sufficiently wide
block in the stated range, the final fourth norm is bounded by a fixed
multiple of the initial sensitivity plus a quarter of the initial fourth norm. -/
theorem localBlock (hfirst : firstMomentStmt) (hloc : localizationStmt)
    (hsums : localSumsStmt) (hshell : shellMomentsStmt) (hpair : pairingStmt) :
    localBlockStmt := by
  intro d cstar hcstar hd
  let : NeZero d := ⟨by omega⟩
  intro R hR
  obtain ⟨F, gf, hf, hgf, hgf', first⟩ := hfirst d cstar hcstar hd R hR
  obtain ⟨C, gc, hfc, hgc, fluct⟩ :=
    score_fluctuation hloc hsums hshell hpair hcstar hd hR F
  have hc : 1 ≤ C := hf.trans hfc
  have hc0 : 0 < C := zero_lt_one.trans_le hc
  obtain ⟨k, hk, hgroup⟩ := choose_groups hd hc0
  obtain ⟨B, hb, hmean⟩ := first k k hk hk
  obtain ⟨h₀, g, hh₀, hg, hsmall⟩ := choose_width hd hc0 hfc hb hk hgroup
  refine ⟨54 * C ^ 4, h₀, min gf (min gc g),
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hc), by omega,
    by positivity, (min_le_left _ _).trans hgf', ?_⟩
  intro γ hγ hγ' P hP ν m h hh hwidth ρ
  obtain ⟨hγf, hγc, hγg⟩ := (show γ ≤ gf ∧ γ ≤ gc ∧ γ ≤ g by
    simpa only [le_min_iff] using hγ')
  have hkh := hh₀.trans hh
  obtain ⟨hr, hr', hx, hn, W, hw, hxw⟩ := fluct γ hγ hγc P hP ν m h k hk hkh hwidth
  refine ⟨hr, hr', ?_⟩
  have ht : 0 ≤ cutoffSensitivity P hP m ν :=
    div_nonneg (mul_nonneg ν.2.le (abs_nonneg _)) (effectiveDiffusivity P hP m ν).2.le
  obtain ⟨he, hδ⟩ := hsmall h hh γ hγg
  have hf0 : 0 < F := zero_lt_one.trans_le hf
  have hi := hmean γ hγ hγf P hP ν m h hkh hwidth
  have hnorm := interpolate_score hx hc0.le hfc (r := (ρ m).toReal)
    ENNReal.toReal_nonneg ht (by positivity) he hδ
    (by rw [ENNReal.ofReal_toReal hr.ne]; exact hi) hw hxw
  rw [hn] at hnorm
  exact (ENNReal.le_ofReal_iff_toReal_le hr'.ne (by positivity)).mp hnorm

end SpontaneousStochasticity.BlockExpansion
