module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Fixed.BlockAdmission
import SpontaneousStochasticity.Fixed.CutoffAdmission
import SpontaneousStochasticity.Fixed.RestoredAdmission
import SpontaneousStochasticity.Fixed.FieldReferences
import SpontaneousStochasticity.Defect.ClassTranspose

/-! # The common fixed-range class and the comparison of references -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Grad Blocks
open scoped ENNReal

private theorem fixed_admission_enlarge {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {ν : {v : ℝ // 0 < v}} {r : ℤ} {A A' ι c : ℝ}
    (hA : A ≤ A') (h : Defect.IsFixedCutoffClass P κ ν r A ι c) :
    Defect.IsFixedCutoffClass P κ ν r A' ι c := by
  obtain ⟨hκ, ⟨hs, hm, hZ⟩, hJ⟩ := h
  refine ⟨hκ, ⟨hs, hm, ?_⟩, hJ⟩
  intro p hp
  exact (hZ p hp).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA
    (Real.rpow_nonneg (zero_le_one.trans hp) _)))

private theorem fixed_admission_and_reference_signed {d : ℕ} [NeZero d]
    {P : ProbabilityMeasure (ShellSequence d)} {f : ShellSequence d → Vec d → Mat d}
    {ν : {v : ℝ // 0 < v}} {r : ℤ} {A ι c S : ℝ}
    (hclass : Defect.IsFixedCutoffClass P f ν r A ι c)
    (hf : IsStationarySkewField P f (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
    (hlo : S / 2 ≤ shellEffectiveConductivity (shellSkewCoeffLaw P ν hf))
    (hhi : shellEffectiveConductivity (shellSkewCoeffLaw P ν hf) ≤ 2 * S)
    (adjoint : Bool) :
    let κ := fun ω x => (if adjoint then (-1 : ℝ) else 1) • f ω x
    Defect.IsFixedCutoffClass P κ ν r A ι c ∧
      ∀ hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r),
        S / 2 ≤ shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) ∧
          shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) ≤ 2 * S := by
  cases adjoint
  · simpa only [Bool.false_eq_true, ite_false, one_smul] using
      (show Defect.IsFixedCutoffClass P f ν r A ι c ∧
          ∀ hκ : IsStationarySkewField P f (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r),
            S / 2 ≤ shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) ∧
              shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) ≤ 2 * S from
        ⟨hclass, fun _ => ⟨hlo, hhi⟩⟩)
  · simp only [ite_true, neg_one_smul]
    refine ⟨Defect.finiteCutoff_class_neg.mpr hclass, fun hκ => ?_⟩
    have hμ : shellSkewCoeffLaw P ν hκ = shellSkewCoeffLaw P ν hf :=
      shellSkewCoeffLaw_neg_eq ν hf
    rw [hμ]
    exact ⟨hlo, hhi⟩

/-- All four fields and their transposes belong to the same finite-range
class. The moment envelope precedes the smallness threshold, and the
reference of each field lies between one half and twice the base cutoff. -/
theorem exists_fixed_field_admission (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℝ, 0 < c → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m r : ℤ) (κ : ShellSequence d → Vec d → Mat d) G,
        Interfaces.Fixed.isFixedCutoffField γ m r κ G →
        Defect.IsFixedCutoffClass P κ ν r A 4 c ∧
          ∀ hκ : IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r),
            let S := (effectiveDiffusivity P hP m ν : ℝ)
            S / 2 ≤ shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) ∧
              shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) ≤ 2 * S := by
  by_cases hd : 2 ≤ d
  · obtain ⟨A₁, hA₁, hcut⟩ := exists_fixed_cutoff_admission d cstar hcstar
    obtain ⟨A₂, _, hneutral⟩ := exists_fixed_neutral_admission hd cstar hcstar
    obtain ⟨γ₃, hγ₃, hγ₃', href⟩ := fixed_block_references d cstar hcstar
    let A := max A₁ A₂
    refine ⟨A, hA₁.trans (le_max_left _ _), ?_⟩
    intro c hc
    obtain ⟨γ₁, hγ₁, hγ₁', hcut⟩ := hcut c hc
    obtain ⟨γ₂, hγ₂, _, hneutral⟩ := hneutral c hc
    let γ₀ := min (min γ₁ γ₂) γ₃
    refine ⟨γ₀, lt_min (lt_min hγ₁ hγ₂) hγ₃, ((min_le_left _ _).trans (min_le_left _ _)).trans hγ₁', ?_⟩
    intro γ hγ hsmall P hP ν m r κ G hfield
    let S := effectiveDiffusivity P hP m ν
    have hγ₁' : γ ≤ γ₁ := hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hγ₂' : γ ≤ γ₂ := hsmall.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hγ₃'' : γ ≤ γ₃ := hsmall.trans (min_le_right _ _)
    have hcut' (r : ℤ) : Defect.IsFixedCutoffClass P
        (fun ω x => retainedShellSum r ∅ ∅ ω x) ν r A 4 c :=
      fixed_admission_enlarge (le_max_left _ _) (hcut γ hγ hγ₁' P hP ν r).1
    obtain ⟨adjoint, hfield⟩ := hfield
    dsimp only at hfield
    rcases hfield with ⟨hr, _, rfl⟩ | ⟨c₁, hc₁, hc₁', hh, hr, h₀, hh₀, hh₀₄, hfield⟩
    · subst r
      have he := (fixed_cutoff_reference_eq hP m ν).1
      refine fixed_admission_and_reference_signed (hcut' m)
        (retainedShellSum_cutoff_isStationarySkewField hP m) (S := S) ?_ ?_ adjoint
      · rw [he]
        linarith only [S.2]
      · rw [he]
        linarith only [S.2]
    · subst r
      let h := blockWidth c₁ γ
      obtain ⟨hn, hm, hnlo, hnhi, _, hme, _, hpe, hplo, hphi⟩ :=
        href γ hγ hγ₃'' P hP ν m c₁ hc₁ hc₁' hh h₀ hh₀ hh₀₄
      rcases hfield with ⟨_, rfl⟩ | ⟨_, hfield | hfield⟩
      · have hN := (hneutral γ hγ hγ₂' P hP ν m c₁ hc₁ hc₁' hh h₀ hh₀ hh₀₄).1
        exact fixed_admission_and_reference_signed (fixed_admission_enlarge (le_max_right _ _) hN)
          hn hnlo hnhi adjoint
      · subst κ
        exact fixed_admission_and_reference_signed (hcut' (m + h))
          (retainedShellSum_cutoff_isStationarySkewField hP (m + h))
          (hpe.symm ▸ hplo) (hpe.symm ▸ hphi) adjoint
      · subst κ
        have hR := (fixed_restored_admission hP ν m h h₀ (by omega) (by omega) (hcut' (m + h))).1
        exact fixed_admission_and_reference_signed hR hm (hme.symm ▸ hplo) (hme.symm ▸ hphi) adjoint
  · refine ⟨1, le_rfl, fun c _ => ⟨1 / 32, by norm_num, le_rfl, ?_⟩⟩
    intro γ _ _ P hP
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact (hd h.dimension).elim

end SpontaneousStochasticity.Fixed
