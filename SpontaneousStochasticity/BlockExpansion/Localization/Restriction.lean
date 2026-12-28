module

public import SpontaneousStochasticity.BlockExpansion.Localization.Equation
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.Localization.Norm
import SpontaneousStochasticity.LocalBlock.GaugeComparison

/-! # Restriction of normalized solutions to fine windows -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Localization

open MeasureTheory Homogenization Pairing Interfaces.Blocksetup Algsuperdiff.Section3.Cutoff
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem load_continuous {U : Set (Vec d)} {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hf : ContinuousOn f U) (hF : ContinuousOn F U) {H : CoeffField d}
    (hH : ContDiff ℝ 2 H) (a b : ℝ) :
    ContinuousOn (fun x => F x + (a * (f x - b)) • blockColumnDivergence H x) U := by
  apply hF.add
  apply (continuousOn_const.mul (hf.sub continuousOn_const)).smul
  apply Continuous.continuousOn
  apply continuous_pi
  intro j
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact ((contDiff_pi.mp (contDiff_pi.mp hH i) j).continuous_fderiv (by norm_num)).clm_apply
    continuous_const

/-- Proposition 5.3. Each normalized solution induces a pair on a fine window
with unchanged gradient and a bound uniform in the window and block widths. -/
theorem restrict_solution (hsk : smoothSkewStmt) (hd : 2 ≤ d) (R : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
      (hP : ShellLaw d γ cstar P) (_ : 0 < γ) (ν : Set.Ioi (0 : ℝ))
      (m h : ℤ) (_ : 0 ≤ h) (ω : OmegaReg d γ) (y : Vec d),
    let U := cube y (m+1)
    let V := cube (0 : Vec d) (m+h+1)
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    let t := (effectiveDiffusivity P hP (m+h) ν : ℝ)
    let β := R * Real.sqrt γ
    let K := pairingLocalCutoffField (m+h) 0 ω.1
    U ⊆ V → t ≤ 6 * s → 0 ≤ β → β ≤ 1/4 → β * (h : ℝ) ≤ R →
    ∀ (adj : Bool) (u : H1Function V) (F : Vec d → Vec d),
    IsLocalPairingSolution (m+h) β ν t (if adj then pairingAdjoint K else K) u F →
    ∃ (w : H1Function U) (L : Vec d → Vec d), w.grad = u.grad ∧
      PairAt (coeff ν m adj ω.1) m β s w L ∧
      holderPairNorm m β s U w.toFun L ≤
        ENNReal.ofReal A * (1 + derivativeSize hP ν m h U ω.1) := by
  obtain ⟨A, hA, hbound⟩ := fine_norm hsk hd R
  refine ⟨A, hA, ?_⟩
  intro γ cstar P hP hγ ν m h hh ω y U V s t β K hUV hts hb hb' hr adj u F hu
  obtain ⟨w, hw, hgrad, he⟩ := equation hP hγ ν m h hh ω adj β (m+1) y hUV u F hu
  let L := recentered hP ν m h ω.1 adj u.toFun F y
  let H := increment hP ν m h ω.1
  obtain ⟨hH, hk⟩ := increment_regular hP ν m h ω.1
  have hn : holderPairNorm m β s U w.toFun L ≤
      ENNReal.ofReal A * (1 + derivativeSize hP ν m h U ω.1) := by
    rw [hw]
    exact hbound m h s t β hh (effectiveDiffusivity P hP m ν).2
      (effectiveDiffusivity P hP (m+h) ν).2 hts hb hb' hr y V hUV H hH hk adj u.toFun F
      hu.1 hu.2.2.1
  have hfin : derivativeSize hP ν m h U ω.1 < ∞ :=
    (LocalBlock.localBlock_forcingGauge_le_derivativeSize H hH m (m+1) (by omega) y
      zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  have hc := hu.1.mono (closure_mono hUV)
  refine ⟨w, L, hgrad, ⟨hw.symm ▸ hc, ?_, hn.trans_lt ?_, he⟩, hn⟩
  · exact load_continuous hc (hu.2.1.mono (closure_mono hUV)) hH (orientation adj * s) (u y)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hfin⟩)

end SpontaneousStochasticity.BlockExpansion.Localization
