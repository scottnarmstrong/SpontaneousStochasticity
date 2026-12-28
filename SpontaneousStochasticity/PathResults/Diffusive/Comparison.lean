module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
import SpontaneousStochasticity.PathResults.Diffusive.Geometry
import SpontaneousStochasticity.ABKHomogenization.Relative
import SpontaneousStochasticity.Sharp.Dyadic.Profile

/-! # Effective diffusivity and the Green operator at the spreading scale -/

public section

namespace SpontaneousStochasticity.PathResults.Diffusive

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

variable {A B C a s R : ℝ} {n : ℤ}

private theorem relative_error {σ f : ℝ} (hγ : 0 < γ ∧ γ ≤ 1/32)
    (hC : 0 < C) (hf : 0 < f) (hσ : 0 < σ)
    (hsmall : γ * gaussianLogScale γ ≤ 1/20)
    (hsmall' : C * Real.sqrt γ * |Real.log γ| ≤ 1/3)
    (hp : |a / f - 1| ≤ 10 * (γ * gaussianLogScale γ))
    (he : |σ - f| ≤ C * Real.sqrt γ * |Real.log γ| * σ) :
    |σ - a| ≤ (3*C+20) * Real.sqrt γ * gaussianLogScale γ * a ∧ a/2 ≤ σ := by
  have hh : |a - f| ≤ 10 * (γ * gaussianLogScale γ) * f := by
    rwa [div_sub_one hf.ne', abs_div, abs_of_pos hf, div_le_iff₀ hf] at hp
  have h₁ := hh.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hsmall] : 10 * (γ * gaussianLogScale γ) ≤ 1/2) hf.le)
  have h₂ := he.trans (mul_le_mul_of_nonneg_right hsmall' hσ.le)
  obtain ⟨hl, hu⟩ := abs_le.mp h₁
  obtain ⟨hl', hu'⟩ := abs_le.mp h₂
  have hfa : f ≤ 2*a := by linarith only [hl]
  have hsa : σ ≤ 3*a := by linarith only [hfa, hu']
  have hs : γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le
    (by nlinarith only [hγ.1, hγ.2])
  have hlog : |Real.log γ| ≤ gaussianLogScale γ := le_add_of_nonneg_left zero_le_one
  have hℓ := gaussianLogScale_pos γ
  have hγ0 := hγ.1
  refine ⟨?_, by linarith only [hu, hl']⟩
  calc
    _ ≤ |σ - f| + |f - a| := abs_sub_le _ _ _
    _ ≤ C * Real.sqrt γ * gaussianLogScale γ * (3*a) +
        10 * (Real.sqrt γ * gaussianLogScale γ) * (2*a) := by
      rw [abs_sub_comm f a]
      exact add_le_add (he.trans (by gcongr)) (hh.trans (by gcongr))
    _ = _ := by ring

/-- Lemma 9.3 (i). The relative estimate also gives the lower bound on
the denominator needed for the Green operator. -/
theorem diffusivity (d : ℕ) (hc : 0 < cstar) :
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ g →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 → ∀ (n : ℤ) (R a : ℝ),
      1 ≤ R → a = Real.sqrt (cstar/γ) * R^γ →
      cstar⁻¹ ≤ gaussianLogScale γ → γ * gaussianLogScale γ ≤ 1/20 →
      γ ≤ (3 : ℝ)^n / R → (3 : ℝ)^n / R ≤ γ⁻¹ →
      |(effectiveDiffusivity P hP n ν : ℝ) - a| ≤ C * Real.sqrt γ * gaussianLogScale γ * a ∧
        a/2 ≤ (effectiveDiffusivity P hP n ν : ℝ) := by
  obtain ⟨g, C, hg, hg', hC, hrel⟩ := ABKHomogenization.effectiveDiffusivity_relative d cstar hc
  refine ⟨g, 3*C+20, hg, by positivity, ?_⟩
  intro γ hγ hcut P hP ν hν n R a hR ha hlog hsmall hl hu
  obtain ⟨hs, he⟩ := hrel γ hγ hcut P hP
  have hp := Sharp.Dyadic.profile hγ hc (zero_lt_one.trans_le hR)
    ν.2 (hν.trans (Real.one_le_rpow hR hγ.le)) hlog hsmall n hl hu
  rw [ha]
  exact relative_error ⟨hγ, hcut.trans hg'⟩ hC (by positivity)
    (effectiveDiffusivity P hP n ν).2 hsmall hs hp (he n ν)

private theorem norm_bound {e σ L : ℝ} (hB : 0 < B) (hC : 0 < C) (he : 0 ≤ e)
    (ha : 0 < a) (hs : 0 < s) (hL : 0 ≤ L)
    (hside : L ≤ (27*A)^2 * gaussianLogScale γ * (a*s))
    (herr : |σ - a| ≤ C * Real.sqrt γ * gaussianLogScale γ * a) (hσ : a/2 ≤ σ) :
    (B*e + |a - σ| / a) * L / σ ≤
      2 * (B+C) * (27*A)^2 * (e + Real.sqrt γ * gaussianLogScale γ) *
        gaussianLogScale γ * s := by
  have hℓ := gaussianLogScale_pos γ
  have hs0 := (half_pos ha).trans_le hσ
  have hd : |a - σ| / a ≤ C * Real.sqrt γ * gaussianLogScale γ := by
    rwa [abs_sub_comm, div_le_iff₀ ha]
  have hk : B*e + |a - σ| / a ≤ (B+C) * (e + Real.sqrt γ * gaussianLogScale γ) := by
    rw [add_mul, mul_add B, mul_add C]
    linarith only [hd, mul_nonneg hB.le
      (show 0 ≤ Real.sqrt γ * gaussianLogScale γ by positivity), mul_nonneg hC.le he]
  calc
    _ ≤ (B+C) * (e + Real.sqrt γ * gaussianLogScale γ) *
          ((27*A)^2 * gaussianLogScale γ * (a*s)) / (a/2) := by gcongr
    _ = _ := by field_simp

/-- Lemma 9.3 (iv). For each center and sign use the full event
of Lemma 9.2 with the chosen comparison diffusivity. -/
theorem green_bound {hg : 0 < γ ∧ γ ≤ 1/32} {hP : ShellLaw d γ cstar P}
    {ν : Ioi (0 : ℝ)} {E : ShellSequence d → ℝ} {F : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hF : 2 * (B+C) * (27*A)^2 ≤ F)
    (hE : ∀ j, 0 ≤ E j) (h : greenEstimates hg hP ν n B E)
    (ha : 0 < a) (hs : 0 < s) (hside : diffusiveSide γ A a s n)
    (herr : |(effectiveDiffusivity P hP n ν : ℝ) - a| ≤ C * Real.sqrt γ * gaussianLogScale γ * a)
    (hσ : a/2 ≤ (effectiveDiffusivity P hP n ν : ℝ))
    (z : Vec d) (neg : Bool) :
    ∀ᵐ j ∂P.toMeasure, ∃ hj : j ∈ OmegaReg d γ,
      let Q := openCube z ((3 : ℝ)^n)
      let k := anchoredStream hg ⟨j, hj⟩
      ∃ G, greenDifference Q ν a (if neg then -k else k) G ∧
        greenNorm Q G ≤ ENNReal.ofReal
          (F * (E (signedShift z neg j) + Real.sqrt γ * gaussianLogScale γ) *
            gaussianLogScale γ * s) := by
  filter_upwards [(h z neg).2] with j hj
  obtain ⟨hj, _, hG⟩ := hj
  obtain ⟨G, hG, hb⟩ := hG a ha
  have he := hE (signedShift z neg j)
  have hℓ := gaussianLogScale_pos γ
  refine ⟨hj, G, hG, hb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact (norm_bound hB hC he ha hs (by positivity) (side_upper ha hs hside) herr hσ).trans
    (by gcongr)

end

end SpontaneousStochasticity.PathResults.Diffusive
