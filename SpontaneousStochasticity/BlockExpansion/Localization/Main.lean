module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.Localization.Cover
import SpontaneousStochasticity.BlockExpansion.Localization.Partition
import SpontaneousStochasticity.BlockExpansion.Localization.Piece
import SpontaneousStochasticity.Pairing.Characterization
import SpontaneousStochasticity.Dirmean.Bump
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # Localization of the pairing to complete groups of fine cubes -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Pairing Interfaces.Dirmean
open scoped ENNReal

namespace Localization

variable {d : ℕ} {m h k l : ℤ} {X S : Finset (Vec d)} {G : Vec d → Finset (Vec d)}
  {γ cstar B C R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem gradient_partition (hc : GroupCover m h k l X S G)
    {χ φ : Vec d → ℝ} (hχ : isDirichletCellBump m B χ)
    (hφ : IsLocalPairingTest (m+h) (cube 0 (m+h)) φ)
    (u v : H1Function (cube (0 : Vec d) (m+h+1))) :
    volumeAverage (cube 0 (m+h)) (fun x => φ x * vecDot (u.grad x) (v.grad x)) =
      (3 : ℝ) ^ (-(d : ℤ) * h) * ∑ y ∈ S, volumeAverage (cube y m)
        (fun x => (χ (x-y) * φ x) * vecDot (u.grad x) (v.grad x)) := by
  let f := fun x => φ x * vecDot (u.grad x) (v.grad x)
  have hsub : cube (0 : Vec d) (m+h) ⊆ cube 0 (m+h+1) := by
    intro x hx
    apply Set.mem_pi.2
    intro i hi
    have hh := Set.mem_pi.1 hx i hi
    simp only [Set.mem_Ioo] at hh ⊢
    have hside := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show m+h ≤ m+h+1 by omega)
    constructor <;> linarith only [hh, hside]
  obtain ⟨K, hK⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hf : IntegrableOn f (cube 0 (m+h)) :=
    IntegrableOn.mono_set ((integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2).bdd_mul
      hφ.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hK)) hsub
  have he : (cube 0 (m+h)).indicator f = f := by
    funext x
    by_cases hx : x ∈ cube (0 : Vec d) (m+h)
    · exact Set.indicator_of_mem hx f
    have hz : φ x = 0 := by
      by_contra hn
      exact hx (hφ.2.2.1 (subset_tsupport _ hn))
    rw [Set.indicator_of_notMem hx]
    simp only [f, hz, zero_mul]
  have hp := partition hc B χ hχ f hf
  simpa only [he, f, mul_assoc] using hp

private theorem sum_bound {ι : Type*} (T : Finset ι) {a b C J : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (I : ι → ℝ) (W : ι → ℝ≥0∞)
    (he : J = b * ∑ y ∈ T, I y)
    (hp : ∀ y ∈ T, ENNReal.ofReal (a * |I y|) ≤ ENNReal.ofReal C * W y) :
    ENNReal.ofReal (a * |J|) ≤ ENNReal.ofReal (C * b) * ∑ y ∈ T, W y := by
  rw [he, abs_mul, abs_of_nonneg hb]
  calc
    _ ≤ ENNReal.ofReal (a * (b * ∑ y ∈ T, |I y|)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hb) ha)
    _ = ENNReal.ofReal b * ∑ y ∈ T, ENNReal.ofReal (a * |I y|) := by
      rw [mul_left_comm, ENNReal.ofReal_mul hb, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg ha (abs_nonneg _))]
    _ ≤ ENNReal.ofReal b * ∑ y ∈ T, ENNReal.ofReal C * W y :=
      mul_le_mul_right (Finset.sum_le_sum hp) _
    _ = _ := by rw [← Finset.mul_sum, ENNReal.ofReal_mul hC]; ac_rfl

/-- Passing from the finitely many uniform estimates to the supremum
preserves the individual weight at each fine center. -/
private theorem score_bound (hc : GroupCover m h k l X S G) (hC : 0 < C)
    (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) {χ : Vec d → ℝ}
    (hχ : isDirichletCellBump m B χ) (ω : ShellSequence d)
    (hp : ∀ y ∈ S, Piece hP ν m h R C χ y ω) :
    localPairingRandomScore hP R (m+h) ν 0 ω ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(d : ℤ) * h)) *
        ∑ y ∈ S, (1 + derivativeSize hP ν m h (cube y (m+1)) ω) ^ 2 *
          localPairingRandomScore hP R m ν y ω := by
  conv_lhs => unfold localPairingRandomScore
  rw [localPairingScore_eq_iSup_ambient]
  refine iSup_le fun φ => iSup_le fun u => iSup_le fun v => ?_
  have he := gradient_partition hc hχ φ.2 u.1.1 v.1.1
  exact sum_bound S (div_nonneg ν.2.le (effectiveDiffusivity P hP (m+h) ν).2.le)
    (by positivity) hC.le _ _ he (fun y hy => hp y hy φ u v)

end Localization

/-- Proposition 5.3, Step 1. Complete groups give an exact partition and a
simultaneous upper bound for the top score by weighted lower scores. -/
theorem localization (hsk : smoothSkewStmt) (hp : pairingStmt) : localizationStmt := by
  intro d cstar hc hd R hR
  obtain ⟨B, hB, hbump⟩ := Dirmean.exists_dirichlet_cell_bump d
  obtain ⟨C, γ₀, hC, hg, hg', hpiece⟩ := Localization.piece_bound hsk hp hd hc R B hB hR
  refine ⟨C, γ₀, hC, hg, hg', ?_⟩
  intro m h k l hk hl hh
  obtain ⟨X, S, G, hcover⟩ := Localization.cover d hk hl hh m
  refine ⟨X, S, G, hcover, Localization.partition hcover, ?_⟩
  intro γ hγ hsmall hu P hP ν
  obtain ⟨χ, hχ⟩ := hbump m
  have he : ∀ᵐ ω ∂P.toMeasure, ∀ y ∈ S, Localization.Piece hP ν m h R C χ y ω := by
    apply (ae_ball_iff S.countable_toSet).2
    intro y hy
    obtain ⟨x, hx, hxy⟩ := (hcover.2.2.2.1 y).1 hy
    obtain ⟨hg, _, hsub⟩ := hcover.2.1 x hx
    exact hpiece m h (by omega) χ hχ γ hγ hsmall hu P hP ν y
      ((Localization.fine_subset hk hl ((hg.2 y).mp hxy).2).trans hsub)
  exact he.mono (fun ω hω => Localization.score_bound hcover hC hP ν hχ ω hω)

end SpontaneousStochasticity.BlockExpansion
