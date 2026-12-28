module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
import SpontaneousStochasticity.CurrentResults.Defects.Limit
import SpontaneousStochasticity.Cellprob.CellEvent
import SpontaneousStochasticity.Domain.CutoffBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Local dissipation on every sequence with bounded dyadic factors

The scale indices are fixed before the graph pair and the window. Only the
constant in the negative Sobolev estimate depends on the containing cube.
-/

public section

namespace SpontaneousStochasticity.CurrentResults.Defects

open Algsuperdiff.Frozen.Assumptions Cellprob Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ}

theorem negate_twice (j : ShellSequence d) :
    ShellField.negateSequence (ShellField.negateSequence j) = j := by
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

/-- Reversal interchanges the two entries of the supremum, so the same
scale indices work for both signs of the stream. -/
theorem budget_negate (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ) (a δ : ℝ) :
    dyadicBudget hg (Gauge.negateOmegaReg k) a δ = dyadicBudget hg k a δ := by
  have he : Gauge.negateOmegaReg (Gauge.negateOmegaReg k) = k :=
    Subtype.ext (negate_twice k.1)
  funext i
  simp only [dyadicBudget, iSup_bool_eq, Bool.false_eq_true, ite_true, ite_false, he, sup_comm]

theorem exists_indices {K : ℕ → ℝ≥0∞} (hK : GoodFactors K) :
    ∃ I : ℕ → ℕ, StrictMono I ∧ (⨆ n, K (I n)) < ⊤ := by
  obtain ⟨B, I, hB, hI, hi⟩ := cellprob_bounded_dyadic_subsequence hK.2.1
  exact ⟨I, hI, (iSup_le hi).trans_lt hB⟩

theorem dyadic_tendsto {I : ℕ → ℕ} (hI : StrictMono I) :
    Tendsto (fun n => cellDyadicViscosity (I n)) atTop rightZero := by
  have ht : Tendsto cellDyadicViscosity atTop rightZero := by
    rw [rightZero, tendsto_comap_iff]
    change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] (0 : ℝ))
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)
  exact ht.comp hI.tendsto_atTop

theorem dyadic_interval (i : ℕ) :
    (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ (cellDyadicViscosity i).1 ∧
      (cellDyadicViscosity i).1 ≤ (2 : ℝ) ^ (-(i : ℤ)) := by
  have he : (cellDyadicViscosity i).1 = (2 : ℝ) ^ (-(i : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    rfl
  rw [he]
  exact ⟨zpow_le_zpow_right₀ (by norm_num) (by omega), le_rfl⟩

private theorem gradient_component (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : PosReal) (M : ℕ+) {R T A F : ℝ} {B : ℝ → ℝ} (hB : ∀ s, 0 ≤ B s)
    (hr : 0 ≤ R) (hrt : R ≤ T)
    (hb : GradientBounds hg k ν M R (5 * γ / 4) A B)
    (z : H1Function (triadicCube d M : Set (Vec d)))
    (J : CurrentWithDivergence (triadicCube d M))
    (hJ : ‖J.1.2‖ ≤ 2 * F) (he : (currentEnergy hg k ν z J).toReal ≤ F ^ 2)
    (hf : 0 ≤ F) (i : Fin d) :
    HasSobolevNormLE (-(3 * γ / 4))
      ((triadicCube d M : Set (Vec d)).indicator (fun x => z.grad x i))
      (B (1 - 3 * γ / 4) * (Real.sqrt T * F + T * (2 * F))) := by
  let s := 1 - 3 * γ / 4
  have hs : 0 < s := by dsimp only [s]; linarith only [hg.2]
  have hs' : s < 1 - 5 * γ / 4 / 2 := by dsimp only [s]; linarith only [hg.1]
  obtain ⟨b, hb', hsum⟩ := (hb z J).2.2 s hs hs'
  have hi : b i ≤ Real.sqrt (∑ l, b l ^ 2) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (Finset.single_le_sum (fun l _ => sq_nonneg (b l)) (Finset.mem_univ i))))
  have hroot := (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq hf)
  have hc := hb' i
  rw [show s - 1 = -(3 * γ / 4) by dsimp only [s]; ring] at hc
  obtain ⟨U, V, hU, hV, hnorm⟩ := hc
  refine ⟨U, V, hU, hV, hnorm.trans (hi.trans (hsum.trans ?_))⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (Real.sqrt_le_sqrt hrt) hroot (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul hrt hJ (norm_nonneg _) (hr.trans hrt))) (hB s)

/-- Proposition 2.13 gives the gradient estimate on the smallest containing
cube along the originally specified sequence in Lemma 10.9(iii). -/
theorem dyadic_limit (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (K : ℕ → ℝ≥0∞) (A : ℝ) (B : ℝ → ℝ) (hB : ∀ s, 0 ≤ B s)
    (hb : ∀ i M, GradientBounds hg k (cellDyadicViscosity i) M
      ((3 : ℝ) ^ ((1 : ℝ) * M.val) * (K i).toReal) (5 * γ / 4) A B)
    (I : ℕ → ℕ) (hI : StrictMono I) (hK : (⨆ n, K (I n)) < ⊤)
    {G : Opens (Vec d)} (hG : Interfaces.Domain.isScalarGeneratorDomainSet G)
    {u v : ScalarL2 (G : Set (Vec d))} (ha : UnitApproximation (anchoredStream hg k) G u v)
    {w : PosReal → H1Function (G : Set (Vec d))}
    (hw : ∀ r, UnitSolution (anchoredStream hg k) G (u - v) r (w r))
    (χ ζ : 𝓓(G, ℝ)) (hχζ : tsupport (⇑χ) ⊆ interior {x | ζ x = 1})
    {D : ℝ} (hD : IsLocalDissipation γ (anchoredStream hg k) u v χ D) :
    let ν := fun n => cellDyadicViscosity (I n)
    Tendsto (fun n => ∫ x in (G : Set (Vec d)),
      χ x * (ν n).1 * vecNormSq ((w (ν n)).grad x)) atTop (𝓝 D) := by
  intro ν
  obtain ⟨M, hζ, hmin⟩ := Domain.domain_smallest_centered_cube _ ζ.hasCompactSupport
  have hW : triadicCube d M ≤ G := by
    rcases hG with rfl | ⟨m, rfl⟩
    · exact le_top
    · exact hmin m ζ.tsupport_subset
  let T := (3 : ℝ) ^ ((1 : ℝ) * M.val) * (⨆ n, K (I n)).toReal
  let F := ‖u - v‖
  refine limit_of_gradient hg k ha hw χ ζ hχζ hD M hW hζ ν (dyadic_tendsto hI)
    (B (1 - 3 * γ / 4) * (Real.sqrt T * F + T * (2 * F))) ?_
  intro n Q z J _ hJ he i
  have hrt : (3 : ℝ) ^ ((1 : ℝ) * M.val) * (K (I n)).toReal ≤ T :=
    mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hK.ne (le_iSup (fun n => K (I n)) n)) (by positivity)
  exact gradient_component hg k (ν n) M hB (by positivity) hrt (hb (I n) M)
    (z.restrict Q.isOpen hW) J hJ he (norm_nonneg _) i

end SpontaneousStochasticity.CurrentResults.Defects
