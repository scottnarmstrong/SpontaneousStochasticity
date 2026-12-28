module

public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Moments
public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Group
public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Budget

/-! # Integrable majorants independent of the test and solution data -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A nonnegative integrable majorant with its expected value bounded by a. -/
structure Majorant (P : ProbabilityMeasure (ShellSequence d))
    (f : ShellSequence d → ℝ) (a : ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ f ω
  integrable : Integrable f P.toMeasure
  mean : (∫ ω, f ω ∂P.toMeasure) ≤ a

namespace Majorant

variable {a b : ℝ} {f g : ShellSequence d → ℝ}

theorem mono (hf : Majorant P f a) (h : a ≤ b) : Majorant P f b :=
  ⟨hf.nonneg, hf.integrable, hf.mean.trans h⟩

theorem add (hf : Majorant P f a) (hg : Majorant P g b) :
    Majorant P (fun ω => f ω + g ω) (a + b) := by
  refine ⟨fun ω => add_nonneg (hf.nonneg ω) (hg.nonneg ω), hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.mean hg.mean

theorem scale (hf : Majorant P f a) (hb : 0 ≤ b) :
    Majorant P (fun ω => b * f ω) (b * a) := by
  refine ⟨fun ω => mul_nonneg hb (hf.nonneg ω), hf.integrable.const_mul b, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.mean hb

theorem sum {ι : Type*} (I : Finset ι) {F : ι → ShellSequence d → ℝ}
    (hF : ∀ i ∈ I, Majorant P (F i) a) :
    Majorant P (fun ω => ∑ i ∈ I, F i ω) (I.card * a) := by
  have hi := fun i h => (hF i h).integrable
  refine ⟨fun ω => Finset.sum_nonneg fun i h => (hF i h).nonneg ω,
    integrable_finsetSum I hi, ?_⟩
  rw [integral_finsetSum I hi]
  exact (Finset.sum_le_sum fun i h => (hF i h).mean).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul])

theorem lintegral {X : ShellSequence d → ℝ≥0∞}
    (hf : Majorant P f a) (hx : ∀ᵐ ω ∂P.toMeasure, X ω ≤ ENNReal.ofReal (f ω)) :
    (∫⁻ ω, X ω ∂P.toMeasure) ≤ ENNReal.ofReal a := by
  refine (lintegral_mono_ae hx).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable
    (Filter.Eventually.of_forall hf.nonneg)]
  exact ENNReal.ofReal_le_ofReal hf.mean

end Majorant

variable {ν : Set.Ioi (0 : ℝ)} {m h k l : ℤ} {R A B C E U V θ ρ : ℝ}
  {χ : Vec d → ℝ} {G : Finset (Vec d)}
  {N : Vec d → ShellSequence d → Mat d} {K X M : Vec d → ShellSequence d → ℝ}
  {e : ShellSequence d → ℝ}

theorem error_mean (hb : 0 ≤ B) (hc : 0 ≤ C) (ha : 0 ≤ A) (he : 0 ≤ E)
    {f g x : ShellSequence d → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) (hf' : Moment P 16 A f)
    (hg : ∀ ω, 1 ≤ g ω) (hg' : Moment P 64 C g)
    (hx : ∀ ω, 0 ≤ x ω) (hx' : Bound P 2 x ρ)
    (he0 : ∀ ω, 0 ≤ e ω) (he' : Moment P 8 (E * small γ h) e) :
    Majorant P (fun ω => cost B (freeze d B * decay l) (f ω * C)
      (g ω * (C * decay l + e ω)) (x ω))
      (cost B (freeze d B * decay l) (A * C)
        (C * (C * decay l + E * small γ h)) ρ) := by
  have hT : 0 ≤ freeze d B * decay l := by unfold freeze decay; positivity
  have hl : 0 ≤ decay l := by unfold decay; positivity
  have hD := Bound.difference hc (mul_nonneg hc hl) (mul_nonneg he (small_nonneg γ h)) hg' he'
  obtain ⟨hi,hm⟩ := Bound.cost_mean (Bound.affine hc ha hf') hD hx' hb hT
  exact ⟨fun ω => cost_nonneg hb hT (mul_nonneg (hf ω) hc)
    (mul_nonneg (zero_le_one.trans (hg ω)) (add_nonneg (mul_nonneg hc hl) (he0 ω)))
    (hx ω), hi, hm⟩

/-- A common majorant on one group. Only the multipliers and the group
error are fixed before the supremum. The slopes need no measurable choice. -/
theorem group_majorant [NeZero d] {hP : ShellLaw d γ cstar P} {z : Vec d}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hh : k+l+2 ≤ h)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (ha : 0 ≤ A) (he : 0 ≤ E)
    (hu : 0 ≤ U) (ht : 0 ≤ θ) (hr : 0 ≤ ρ)
    (hχ : isDirichletCellBump (m+0) B χ)
    (hG : IsGroup m k z G) (hn : G.card = 3 ^ (d*(k+1).toNat))
    (hV : cube z (m+k+l+1) ⊆ cube (0 : Vec d) (m+h+1))
    (hK : ∀ y, (∀ ω, 0 ≤ K y ω) ∧ Moment P 16 A (K y))
    (hX : ∀ y, (∀ ω, 0 ≤ X y ω) ∧ Bound P 2 (X y) ρ)
    (hd : ∀ y, ∀ᵐ ω ∂P.toMeasure, CellData ν m ω (R * Real.sqrt γ)
      (effectiveDiffusivity P hP m ν) χ y (N y ω) (K y ω) (X y ω))
    (hm : Majorant P (fun ω => matrixOperatorNorm (∑ y ∈ G, N y ω))
      ((3 : ℝ) ^ (-(d : ℤ)) * G.card * θ +
        A * (Real.sqrt γ * G.card + Real.sqrt G.card) * ρ))
    (hcost : cost B (freeze d B * decay l) (A * C)
        (C * (C * decay l + E * small γ h)) ρ ≤ (U * decay l + V * small γ h) * ρ)
    (he0 : ∀ ω, 0 ≤ e ω) (he' : Moment P 8 (E * small γ h) e)
    (hM : ∀ y ∈ G, (∀ ω, 1 ≤ M y ω) ∧ Moment P 64 C (M y))
    (happ : ∀ᵐ ω ∂P.toMeasure, ∀ (adj : Bool) (f : H1Function (cube (0 : Vec d) (m+h+1)))
      (F : Vec d → Vec d),
      PairAt (coeff ν (m+h) adj ω) (m+h) (R * Real.sqrt γ) (effectiveDiffusivity P hP (m+h) ν)
        f F →
      holderPairNorm (m+h) (R * Real.sqrt γ) (effectiveDiffusivity P hP (m+h) ν)
        (cube 0 (m+h+1)) f.toFun F ≤ 1 →
      Approx hP ν m h ω (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν) C G
        (fun y => M y ω * (C * decay l + e ω)) adj f F) :
    ∃ b : ShellSequence d → ℝ, Majorant P b (G.card *
        price (C*C + C*C*A + U) (C*C*A + V) θ ρ (gain d k) (decay l) (small γ h)) ∧
      ∀ᵐ ω ∂P.toMeasure, GroupBound ν m h ω (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν)
        (effectiveDiffusivity P hP (m+h) ν) χ G (b ω) := by
  let D := fun y ω => M y ω * (C * decay l + e ω)
  let Y := fun y ω => cost B (freeze d B * decay l) (K y ω * C) (D y ω) (X y ω)
  have hy : ∀ y ∈ G, Majorant P (Y y) ((U * decay l + V * small γ h) * ρ) := by
    intro y h
    exact (error_mean hb hc ha he (hK y).1 (hK y).2 (hM y h).1 (hM y h).2 (hX y).1
      (hX y).2 he0 he').mono hcost
  have hw : (3 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
    simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
      (show -(d : ℤ) ≤ 0 by omega)
  have hb' := ((hm.scale (mul_nonneg hc hc)).add (Majorant.sum G hy)).mono
    (group_price hu ht hr (by unfold gain; positivity) (by unfold decay; positivity)
      (by positivity) hc ha (le_add_of_nonneg_right (by positivity)) hw (fluctuation hk hn))
  refine ⟨_, hb', ?_⟩
  have hall : ∀ᵐ ω ∂P.toMeasure, ∀ y ∈ G, CellData ν m ω (R * Real.sqrt γ)
      (effectiveDiffusivity P hP m ν) χ y (N y ω) (K y ω) (X y ω) :=
    G.eventually_all.mpr fun y _ => hd y
  filter_upwards [hall, happ] with ω hω hω'
  exact group_bound hk hl hh hb hc hχ hG hV hω (fun y _ => (hK y).1 ω)
    (fun y h => mul_nonneg (zero_le_one.trans ((hM y h).1 ω))
      (add_nonneg (mul_nonneg hc (by unfold decay; positivity)) (he0 ω))) hω'

end SpontaneousStochasticity.BlockExpansion.FirstMoment
