module

public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Pairs
import SpontaneousStochasticity.LocalBlock.ParentTests
import SpontaneousStochasticity.LocalBlock.TestProduct
import Homogenization.Ambient.BlockMatrix
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # The test frozen on one group and the four local errors -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

noncomputable abbrev weighted (ψ : Vec d → ℝ) (u v : Vec d → Vec d) (z : Vec d) :=
  ψ z * vecDot (u z) (v z)

/-- The test size and support needed for a single pairing. -/
def Test (m : ℤ) (y : Vec d) (ψ : Vec d → ℝ) (B : ℝ) : Prop :=
  ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ cube y m ∧
    pairingTestSize m ψ ≤ ENNReal.ofReal B

open LocalBlock in
theorem tests [NeZero d] {m h k l : ℤ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hh : k+l+2 ≤ h) {B : ℝ} (hB : 0 ≤ B) {χ φ : Vec d → ℝ}
    (hχ : isDirichletCellBump (m+0) B χ) (hφ : IsLocalPairingTest (m+h) (cube 0 (m+h)) φ)
    {x y : Vec d} (hy : y ∈ cube x (m+k)) :
    let ψ := fun z => χ (z-y)
    Test m y (ψ * φ) B ∧
    Test m y (fun z => ψ z * (φ z - φ x)) ((2 * d + 1 : ℝ) * B * (3 : ℝ) ^ (-l)) := by
  intro ψ
  obtain ⟨hc, hs, hQ, hb⟩ := localBlock_childBump_test m 0 le_rfl B χ hχ y
  rw [add_zero] at hQ
  refine ⟨⟨hc.mul hφ.1, hs.mul_right, tsupport_mul_subset_left.trans hQ, ?_⟩,
    ⟨hc.mul (hφ.1.sub contDiff_const), hs.mul_right, tsupport_mul_subset_left.trans hQ, ?_⟩⟩
  · exact (localBlock_pairingTestSize_mul m ψ φ hc hφ.1).trans
      ((mul_le_mul' hb (localBlock_pairingTestSize_le_one (by omega : m ≤ m+h) hφ)).trans
        (mul_one _).le)
  · have hr := localBlock_childSupport_parentRadius m 0 k (by omega) y x (by
      rw [add_zero]
      exact fun i => ⟨(hy i (Set.mem_univ _)).1.le, (hy i (Set.mem_univ _)).2.le⟩) B χ hχ
    rw [add_zero] at hr
    refine (localBlock_centeredTestSize_le m (m+h) φ ψ hφ.1 hc hφ.2.2.2 B _
      hB hb (zpow_le_zpow_right₀ (by norm_num) (by omega)) x hr).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega))
      (by positivity)

/-- The uniform estimate of Lemma 4.16 on gradients with continuous representatives. -/
def PairBound (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (ω : ShellSequence d) (β s : ℝ)
    (y : Vec d) (X : ℝ) : Prop :=
  ∀ {u v : Vec d → Vec d} {a b : ℝ} {ψ : Vec d → ℝ} {B : ℝ},
    Controlled (coeff ν m false ω) m β s (cube y (m+1)) u a →
    Controlled (coeff ν m true ω) m β s (cube y (m+1)) v b →
    Test m y ψ B → 0 ≤ a → 0 ≤ b → 0 ≤ B →
    IntegrableOn (weighted ψ u v) (cube y m) ∧
    |(ν.1 / s) * volumeAverage (cube y m) (weighted ψ u v)| ≤ B * a * b * X

theorem pairBound_of_score {ν : Set.Ioi (0 : ℝ)} {m : ℤ} {ω : ShellSequence d}
    {β s : ℝ} (hs : 0 < s) {y : Vec d} {X : ℝ≥0∞} (hX : X < ∞)
    (hp : ∀ (u v : H1Function (cube y (m+1))) (F G : Vec d → Vec d) (φ : Vec d → ℝ),
      PairAt (coeff ν m false ω) m β s u F → PairAt (coeff ν m true ω) m β s v G →
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ cube y m →
      IntegrableOn (weighted φ u.grad v.grad) (cube y m) ∧
      ENNReal.ofReal |ν.1 * volumeAverage (cube y m) (weighted φ u.grad v.grad)| ≤
        pairingTestSize m φ * ENNReal.ofReal s *
        holderPairNorm m β s (cube y (m+1)) u.toFun F *
        holderPairNorm m β s (cube y (m+1)) v.toFun G * X) :
    PairBound ν m ω β s y X.toReal := by
  rintro _ _ a b ψ B ⟨u,F,rfl,hu,ha⟩ ⟨v,G,rfl,hv,hb⟩ ⟨hc,hsu,hQ,hB⟩ ha' hb' hB'
  obtain ⟨hi, h⟩ := hp u v F G ψ hu hv hc hsu hQ
  refine ⟨hi, ?_⟩
  have he := h.trans (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
    hB (le_refl _)) ha) hb) (le_refl X))
  rw [← ENNReal.ofReal_toReal hX.ne, ← ENNReal.ofReal_mul hB',
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at he
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he).trans_eq (by ring)

/-- Error from freezing the affine product and expanding each of the two gradients. -/
noncomputable def cost (B T A D X : ℝ) : ℝ :=
  T * A * A * X + B * D * A * X + B * A * D * X + B * D * D * X

theorem cost_nonneg {B T A D X : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hX : 0 ≤ X) : 0 ≤ cost B T A D X := by unfold cost; positivity

private theorem split_product (ψ φ : Vec d → ℝ) (x : Vec d) (f g u v : Vec d → Vec d) :
    weighted (ψ * φ) f g =
      φ x • weighted ψ u v + weighted (fun z => ψ z * (φ z - φ x)) u v +
      weighted (ψ * φ) (f-u) v + weighted (ψ * φ) u (g-v) +
      weighted (ψ * φ) (f-u) (g-v) := by
  funext z
  have he : vecDot (f z) (g z) = vecDot (u z) (v z) + vecDot ((f-u) z) (v z) +
      vecDot (u z) ((g-v) z) + vecDot ((f-u) z) ((g-v) z) := by
    rw [add_assoc _ (vecDot (u z) ((g-v) z))]
    simp only [← vecDot_add_left, ← vecDot_add_right, Pi.sub_apply, show u z + (f z - u z) = f z by abel,
      show v z + (g z - v z) = g z by abel]
  simp only [weighted, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
  ring

private theorem abs_four {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hd : |d| ≤ D) : |a+b+c+d| ≤ A+B+C+D :=
  (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add ha hb)) hc)) hd)

/-- Only the affine product needs a frozen test. All three other products
contain at least one error gradient. -/
theorem cell_error {ν : Set.Ioi (0 : ℝ)} {m : ℤ} {ω : ShellSequence d}
    {β s B T A D X : ℝ} {x y : Vec d} {φ ψ : Vec d → ℝ} {u v f g : Vec d → Vec d}
    (hp : PairBound ν m ω β s y X)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ht : Test m y (ψ * φ) B) (hz : Test m y (fun z => ψ z * (φ z - φ x)) T)
    (hu : Controlled (coeff ν m false ω) m β s (cube y (m+1)) u A)
    (hv : Controlled (coeff ν m true ω) m β s (cube y (m+1)) v A)
    (hf : Controlled (coeff ν m false ω) m β s (cube y (m+1)) (f-u) D)
    (hg : Controlled (coeff ν m true ω) m β s (cube y (m+1)) (g-v) D)
    (hi : IntegrableOn (weighted ψ u v) (cube y m)) :
    |(ν.1 / s) * volumeAverage (cube y m) (weighted (ψ * φ) f g) -
      φ x * ((ν.1 / s) * volumeAverage (cube y m) (weighted ψ u v))| ≤ cost B T A D X := by
  obtain ⟨i₀, b₀⟩ := hp hu hv hz hA hA hT
  obtain ⟨i₁, b₁⟩ := hp hf hv ht hD hA hB
  obtain ⟨i₂, b₂⟩ := hp hu hg ht hA hD hB
  obtain ⟨i₃, b₃⟩ := hp hf hg ht hD hD hB
  have i := hi.integrable.smul (φ x)
  rw [split_product ψ φ x f g u v, volumeAverage_add (((i.add i₀).add i₁).add i₂) i₃,
    volumeAverage_add ((i.add i₀).add i₁) i₂, volumeAverage_add (i.add i₀) i₁,
    volumeAverage_add i i₀, volumeAverage_smul]
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_four b₀ b₁ b₂ b₃)
  ring

end SpontaneousStochasticity.BlockExpansion.FirstMoment
