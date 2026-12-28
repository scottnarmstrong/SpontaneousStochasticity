module

public import SpontaneousStochasticity.Sharp.Elliptic.Comparison
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.Gauss.Event
import SpontaneousStochasticity.ABKHomogenization.Homogenization

/-! # A measurable comparison event at real moment order -/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Homogenization MeasureTheory Set Gauss
open scoped ENNReal

noncomputable section

/-- The moment scale of the Dirichlet comparison error. -/
@[expose] def errorScale (γ q : ℝ) : ℝ :=
  gaussianLogScale γ ^ 3 * Real.sqrt (γ * (q + gaussianLogScale γ))

/-- The moment bound expressed using the logarithmic scale with a positive floor. -/
theorem comparison_moment_bound {γ q : ℝ} (hγ : 0 < γ) (hq : 1 ≤ q) :
    (Real.sqrt q + Real.sqrt |Real.log γ|) * Real.sqrt γ * |Real.log γ| ^ 3 ≤
      2 * errorScale γ q := by
  let ℓ := gaussianLogScale γ
  have hℓ : 0 ≤ ℓ := (gaussianLogScale_pos γ).le
  have hlog : |Real.log γ| ≤ ℓ := by dsimp [ℓ, gaussianLogScale]; linarith
  have hs : Real.sqrt q + Real.sqrt |Real.log γ| ≤ 2 * Real.sqrt (q + ℓ) := by
    have h1 := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := q) hℓ)
    have h2 := Real.sqrt_le_sqrt (show |Real.log γ| ≤ q + ℓ by linarith)
    linarith
  calc
    _ ≤ (2 * Real.sqrt (q + ℓ)) * Real.sqrt γ * ℓ ^ 3 := by gcongr
    _ = _ := by rw [errorScale, Real.sqrt_mul hγ.le]; ring

/-- For each fixed cube and viscosity there is one measurable comparison
event for all divergence loads, with exponentially small failure probability. -/
theorem comparison_event (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (g₀ : Ioc (0 : ℝ) (1 / 32)) (C : ℝ), 0 < C ∧
      ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ g₀.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : Ioi (0 : ℝ)) (q : ℝ), 1 ≤ q →
          q ≤ C⁻¹ * γ⁻¹ * (gaussianLogScale γ)⁻¹ →
          let s := (effectiveDiffusivity P hP m ν : ℝ)
          let profile := Real.sqrt (ν.1 ^ 2 + cstar * γ⁻¹ * Real.rpow 3 (2 * γ * m))
          |s - profile| ≤ C * Real.sqrt γ * gaussianLogScale γ * s ∧
          ∃ (A : Set (ShellSequence d)) (a : ShellSequence d → ℝ),
            MeasurableSet A ∧ P.toMeasure Aᶜ ≤ ENNReal.ofReal (Real.exp (-q)) ∧
            ∀ j ∈ A, ∃ hj : j ∈ OmegaReg d γ,
              0 ≤ a j ∧ a j ≤ C * errorScale γ q ∧ comparisonAt hg ⟨j, hj⟩ m ν s (a j) := by
  obtain ⟨g₀, B, hg₀, hg₀32, hB, hthm⟩ :=
    ABKHomogenization.homogenization_at_every_scale d cstar hcstar
  let C := 2 * Real.exp 1 * B
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : B ≤ C := by
    dsimp [C]
    have he := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  refine ⟨⟨g₀, hg₀, hg₀32⟩, C, hC, ?_⟩
  intro γ hg hsmall P hP m ν q hq hqr s profile
  obtain ⟨_, hrel, a, ha0, ham, hamom, haae⟩ := hthm γ hg hsmall P hP m ν
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  refine ⟨hrel.trans ?_, ?_⟩
  · have hlog : |Real.log γ| ≤ gaussianLogScale γ := by unfold gaussianLogScale; linarith
    gcongr
  have hqr' : q ≤ B⁻¹ * γ⁻¹ * |Real.log γ|⁻¹ := by
    apply hqr.trans
    have hlog : 0 < |Real.log γ| := abs_pos.mpr (ne_of_lt (Real.log_neg hg.1 (by linarith [hg.2])))
    have hlog' : |Real.log γ| ≤ gaussianLogScale γ := by unfold gaussianLogScale; linarith
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (inv_anti₀ hB hBC) (inv_nonneg.mpr hg.1.le))
      (inv_anti₀ hlog hlog') (inv_nonneg.mpr (gaussianLogScale_pos γ).le)
      (mul_nonneg (inv_nonneg.mpr hB.le) (inv_nonneg.mpr hg.1.le))
  let b := 2 * B * errorScale γ q
  have hb : 0 < b := by
    dsimp [b, errorScale]
    have hℓ := gaussianLogScale_pos γ
    have hγ := hg.1
    have hq₀ : 0 < q := by linarith
    positivity
  have hmom : (∫⁻ j, ENNReal.ofReal (a j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤ ENNReal.ofReal b := by
    refine (hamom q hq hqr').trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = B * ((Real.sqrt q + Real.sqrt |Real.log γ|) * Real.sqrt γ * |Real.log γ| ^ 3) := by ring
      _ ≤ B * (2 * errorScale γ q) := mul_le_mul_of_nonneg_left (comparison_moment_bound hg.1 hq) hB.le
      _ = b := by dsimp [b]; ring
  have hthreshold : C * errorScale γ q = Real.exp 1 * b := by dsimp [C, b]; ring
  have htail := gaussian_measure_error_gt P.toMeasure ham
    (mul_pos (Real.exp_pos 1) hb) (zero_lt_one.trans_le hq) hb.le hmom
  have hratio : b / (Real.exp 1 * b) = Real.exp (-1) := by
    rw [Real.exp_neg]; field_simp
  rw [hratio, ← Real.exp_mul] at htail
  have hrpow : -1 * q = -q := by ring
  rw [hrpow, ← hthreshold] at htail
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp haae)
  let A := Nᶜ ∩ {j | a j ≤ C * errorScale γ q}
  refine ⟨A, a, hNm.compl.inter (measurableSet_le ham measurable_const), ?_, ?_⟩
  · have heq : Aᶜ = N ∪ {j | C * errorScale γ q < a j} := by
      ext j
      simp only [A, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and_or, not_not, not_le, mem_union]
    rw [heq]
    exact (measure_union_le _ _).trans (by rw [hN0, zero_add]; exact htail)
  · intro j hj
    have hgood : j ∉ N := hj.1
    have hgood' : ∃ hj : j ∈ OmegaReg d γ, comparisonAt hg ⟨j, hj⟩ m ν s (a j) := by
      by_contra hn
      exact hgood (hN hn)
    obtain ⟨hjreg, hcomp⟩ := hgood'
    exact ⟨hjreg, ha0 j, hj.2, hcomp⟩

end

end SpontaneousStochasticity.Sharp.Elliptic
