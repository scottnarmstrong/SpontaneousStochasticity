module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.Domain.ZeroExtension
import SpontaneousStochasticity.CurrentOperatorLimit.FourierGradient
import SpontaneousStochasticity.Resolvent.Killed.Resolvent

/-! # The Sobolev bound with the dyadic factor retained -/

public section

namespace SpontaneousStochasticity.CurrentResults.Support

open Homogenization MeasureTheory Yaglom CurrentOperatorLimit
open scoped ENNReal

variable {d : ℕ} {M : ℕ+} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32}
  {k : OmegaReg d γ} {ν : PosReal} {t : ℝ}

private theorem extension_bound (p : DirichletTrial (triadicCube d M)) (ht : t ≤ 1)
    (b : Fin d → ℝ)
    (hb : ∀ l, HasSobolevNormLE (t - 1)
      ((triadicCube d M : Set (Vec d)).indicator (fun x => p.1.toH1Function.grad x l)) (b l)) :
    HasSobolevNormLE t (extendedPotential p)
      (‖potential p‖ + Real.sqrt (∑ l, b l ^ 2)) := by
  let Q : Set (Vec d) := triadicCube d M
  have hQ : MeasurableSet Q := (triadicCube d M).isOpen.measurableSet
  have hbounded : Bornology.IsBounded Q :=
    (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isBoundedDomain.isBounded
  choose g v hg' hv hn using hb
  let w := oplimitZeroExtendL2 hQ (potential p)
  have hd := fun i => Domain.domain_dirichlet_fourier_derivative hQ hbounded p.1 i (g i) (hg' i)
  obtain ⟨z, hz, hnorm⟩ := exists_besselPotential_norm_le_of_gradient
    (EuclideanSpace.basisFun (Fin d) ℝ) ht w g hd v hv b hn
  refine ⟨w, z, oplimitZeroExtendL2_ae hQ _, hz, ?_⟩
  simpa only [w, norm_oplimitZeroExtendL2] using hnorm

private theorem unit_bounds {p : DirichletTrial (triadicCube d M)}
    (hp : trialCost hg k ⟨1, one_pos⟩ ν p ≤ 1) :
    ‖potential p‖ ≤ 1 ∧ ‖p.2.1.2‖ ≤ 1 ∧
      Real.sqrt (currentEnergy hg k ν p.1.toH1Function p.2).toReal ≤ 1 := by
  simp only [trialCost, inv_one, one_mul] at hp
  have hm := ENNReal.ofReal_le_one.mp (le_self_add.trans hp)
  have he := ENNReal.toReal_mono ENNReal.one_ne_top (le_add_self.trans hp)
  rw [ENNReal.toReal_one] at he
  refine ⟨?_, ?_, Real.sqrt_le_one.mpr he⟩
  · nlinarith only [hm, sq_nonneg ‖p.2.1.2‖]
  · nlinarith only [hm, sq_nonneg ‖potential p‖]

/-- A larger upper bound preserves the same Bessel representatives. -/
theorem increase_bound {f : Vec d → ℝ} {A B : ℝ} (h : HasSobolevNormLE t f A)
    (hAB : A ≤ B) : HasSobolevNormLE t f B := by
  obtain ⟨u, v, hu, hv, hn⟩ := h
  exact ⟨u, v, hu, hv, hn.trans hAB⟩

/-- Lemma 10.7. The unit cost bounds the two mass terms and the energy.
The resulting Sobolev bound is linear in the cell factor. -/
theorem coarse_bound {a A K : ℝ} {B : ℝ → ℝ} (hB : 0 ≤ B t) (hK : 1 ≤ K)
    (ht : 0 < t) (ht' : t < 1 - a / 2) (ha : 0 < a)
    (hgrad : GradientBounds hg k ν M K a A B)
    (p : DirichletTrial (triadicCube d M)) (hp : trialCost hg k ⟨1, one_pos⟩ ν p ≤ 1) :
    HasSobolevNormLE t (extendedPotential p) ((1 + 2 * B t) * K) := by
  obtain ⟨hv, hw, he⟩ := unit_bounds hp
  obtain ⟨b, hb, hsum⟩ := (hgrad p.1.toH1Function p.2).2.2 t ht ht'
  apply increase_bound (extension_bound p (by linarith only [ht', ha]) b hb)
  have h0 := zero_le_one.trans hK
  have hs : Real.sqrt K ≤ K := Real.sqrt_le_self_iff.mpr (Or.inr hK)
  have h1 := (mul_le_of_le_one_right (Real.sqrt_nonneg K) he).trans hs
  have h2 := mul_le_of_le_one_right h0 hw
  have h3 := hsum.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB)
  linarith only [h3, hv, hK]

/-- The normalized supremum of the factors controls every dyadic interval. -/
theorem quadratic_bound {K : ℕ → ℝ≥0∞} (hK : GoodFactors K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, (K i).toReal ≤ C * (1 + (i : ℝ)) ^ 2 := by
  let C := ⨆ i : ℕ, K i / (1 + (i : ℝ≥0∞)) ^ 2
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun i => ?_⟩
  have hi : K i / (1 + (i : ℝ≥0∞)) ^ 2 ≤ C := le_iSup (fun j => K j / (1 + (j : ℝ≥0∞)) ^ 2) i
  have hr := ENNReal.toReal_mono hK.2.2.ne hi
  rw [ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_add ENNReal.one_ne_top (by finiteness), ENNReal.toReal_one,
    ENNReal.toReal_natCast] at hr
  exact (div_le_iff₀ (by positivity)).mp hr

end SpontaneousStochasticity.CurrentResults.Support
