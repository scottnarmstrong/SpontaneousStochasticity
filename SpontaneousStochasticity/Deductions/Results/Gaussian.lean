module

public import SpontaneousStochasticity.Deductions.Nondeg.Main
public import SpontaneousStochasticity.Deductions.Shells.Main
public import SpontaneousStochasticity.Gaussian.Law.Characterization
public import SpontaneousStochasticity.Gaussian.Law.Realization
public import SpontaneousStochasticity.Gaussian.Sequence.Law
public import SpontaneousStochasticity.Gaussian.Stationarity.J1
public import SpontaneousStochasticity.Gaussian.Symmetry.Law
public import SpontaneousStochasticity.Gaussian.Profile.Autocorr

/-! # Gaussian shell laws -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Homogenization MeasureTheory Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open SpontaneousStochasticity.Gaussian Algsuperdiff.Frozen.Assumptions.ShellField
open scoped InnerProductSpace

/-- Lemma A.1: Gaussian integrability and the uniform shell tail. -/
theorem shellFernique : shellFerniqueStmt :=
  Shells.shellFernique @Gaussian.isGaussianZeroShellLaw_map_field
    @Gaussian.isGaussianZeroShellLaw_unique @Gaussian.zeroShellLaw_shellSequenceLawOf

/-- Lemma A.1: Gaussian corrector energy by the stationary multiplier. -/
theorem gaussianEnergy : type_of% (@Nondeg.norm_sq_zeroShellPotentialCorrector_gaussian) :=
  @Nondeg.norm_sq_zeroShellPotentialCorrector_gaussian

/-- Lemma A.1: nondegeneracy of the Gaussian shell. -/
theorem gaussianJ4 {d : ℕ} {psi : Vec d → ℝ} {a : ℝ}
    (hpsi : IsShellProfile d psi) (hd : 2 ≤ d) (ha : a ≠ 0)
    (γ : ℝ) (j1 : ShellLawJ1 d (gaussianShellLaw d γ a psi))
    (j2 : ShellLawJ2 d (gaussianShellLaw d γ a psi)) :
    ShellLawJ4 d (gaussianShellLaw d γ a psi) hd j1 j2 :=
  ⟨⟨gaussianCstar d a psi, gaussianCstar_pos hd hpsi ha,
    gaussianEnergy hpsi hd a γ j1 j2⟩⟩

private theorem energy_of_eq {d : ℕ} {psi : Vec d → ℝ} {a : ℝ}
    (hpsi : IsShellProfile d psi) (hd : 2 ≤ d) (γ : ℝ)
    (P : ProbabilityMeasure (ℤ → ShellField d))
    (hP : P = gaussianShellLaw d γ a psi) (j1 : ShellLawJ1 d P) (j2 : ShellLawJ2 d P)
    (e : {e : Vec d // Homogenization.Book.Ch02.vecNorm e = 1}) :
    ‖zeroShellPotentialCorrector P
       (zeroShellRegLaw_stationary_of_zeroShellLaw_stationary P j1.stationary)
       e.1 (memLp_originForcing_of_j2_tail P j2.gaussian_tail e.1 e.2)‖ ^ 2 =
        gaussianCstar d a psi * Real.log 3 := by
  subst P
  exact gaussianEnergy hpsi hd a γ j1 j2 e

/-- Lemma A.1: the disorder constant of the Gaussian shell. -/
theorem gaussianDisorder {d : ℕ} {psi : Vec d → ℝ} {a : ℝ}
    (hpsi : IsShellProfile d psi) (ha : a ≠ 0)
    (γ : ℝ) (M : ABKModel d) (hP : M.P = gaussianShellLaw d γ a psi) :
    Disorder.cstar M = gaussianCstar d a psi :=
  ((Disorder.cstar_characterization M).2.2 _ (gaussianCstar_pos M.shellPrefix.dimension hpsi ha)
    (energy_of_eq hpsi M.shellPrefix.dimension γ M.P hP M.J1 M.J2)).symm

/-- Lemma A.1: the prescribed Gaussian shell law satisfies the standing assumptions. -/
theorem gaussianShell (d : ℕ) (hd : 2 ≤ d) (psi : Vec d → ℝ)
    (hpsi : IsShellProfile d psi) :
    ∃ a0 : ℝ, 0 < a0 ∧ ∀ a : ℝ, 0 < a → a ≤ a0 →
      ∀ γ : ℝ, 0 < γ → γ ≤ (1 : ℝ) / 4 →
        ShellLaw d γ (gaussianCstar d a psi) (gaussianShellLaw d γ a psi) :=
  Shells.shellLaw_gaussianShellLaw @Gaussian.isGaussianZeroShellLaw_map_field
    @Gaussian.isGaussianZeroShellLaw_unique @Gaussian.zeroShellLaw_shellSequenceLawOf
    @Gaussian.shellLawPrefix_shellSequenceLawOf @Gaussian.shellLawJ1_gaussianShellLaw
    @Gaussian.shellLawJ3_gaussianShellLaw (@gaussianJ4) (@gaussianDisorder) d hd psi hpsi

/-- Lemma A.1: the characterized zero shell law is unique. -/
theorem gaussianUnique {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    ∃! μ : ProbabilityMeasure (ShellField d), IsGaussianZeroShellLaw d a psi μ := by
  have h := Gaussian.isGaussianZeroShellLaw_map_field hpsi a
  exact ⟨_, h, fun _ h' => Gaussian.isGaussianZeroShellLaw_unique h' h⟩

/-- Lemma A.1: the chosen law satisfies the Gaussian characterization. -/
theorem gaussianCharacterization {d : ℕ} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (a : ℝ) :
    IsGaussianZeroShellLaw d a psi (gaussianZeroShellLaw d a psi) := by
  rw [Gaussian.gaussianZeroShellLaw_eq_map hpsi a]
  exact Gaussian.isGaussianZeroShellLaw_map_field hpsi a

private theorem scale_amplitude (d : ℕ) (a r : ℝ) (psi : Vec d → ℝ) :
    gaussianCstar d (a * r) psi = gaussianCstar d a psi * r ^ 2 := by
  simp only [gaussianCstar, mul_pow, div_mul_eq_mul_div₀]
  congr 1
  ac_rfl

/-- Lemma A.1: small prescribed disorder constants are realized by a Gaussian shell law. -/
theorem shellLawExists (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ γ : ℝ, 0 < γ → γ ≤ (1 : ℝ) / 4 →
        ∃ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P := by
  let psi := standardShellProfile d
  have hpsi : IsShellProfile d psi :=
    isShellProfile_standardShellProfile d (by omega)
  obtain ⟨a0, ha0, hShell⟩ := gaussianShell d hd psi hpsi
  let c0 := gaussianCstar d a0 psi
  have hc0 : 0 < c0 := gaussianCstar_pos hd hpsi ha0.ne'
  refine ⟨c0, hc0, ?_⟩
  intro cstar hcstar hle γ hγ hγ'
  have hr : 0 < cstar / c0 := div_pos hcstar hc0
  let a := a0 * Real.sqrt (cstar / c0)
  have ha : 0 < a := mul_pos ha0 (Real.sqrt_pos.2 hr)
  have ha' : a ≤ a0 := mul_le_of_le_one_right ha0.le
    (Real.sqrt_le_one.2 ((div_le_one hc0).2 hle))
  have he : gaussianCstar d a psi = cstar := calc
    gaussianCstar d a psi = c0 * Real.sqrt (cstar / c0) ^ 2 :=
      scale_amplitude d a0 _ psi
    _ = c0 * (cstar / c0) := by rw [Real.sq_sqrt hr.le]
    _ = cstar := mul_div_cancel₀ cstar hc0.ne'
  refine ⟨gaussianShellLaw d γ a psi, ?_⟩
  rw [← he]
  exact hShell a ha ha' γ hγ hγ'

end SpontaneousStochasticity.Deductions.Results
