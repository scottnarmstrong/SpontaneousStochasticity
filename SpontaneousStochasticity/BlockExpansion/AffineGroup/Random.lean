module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Moment
public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Cover
import SpontaneousStochasticity.BlockExpansion.AffineGroup.Equation

/-! # Simultaneous control of the ellipticities, defects and derivative gauge -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem signed_bound {a A B C : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (G : Finset (Vec d)) {J : ℕ} (hG : G.card ≤ J)
    (Z D : ShellSequence d → ℝ) (T : Vec d → ShellSequence d → ℝ)
    (hZ : Moment P 32 A Z) (hD : Moment P 32 (B*a) D)
    (hT : ∀ y, Moment P 32 (C*a) (T y)) :
    ∃ Y : ShellSequence d → ℝ, Bound P (A + B + J*C) Y ∧
      ∀ ω, Z ω ≤ Y ω ∧ D ω ≤ a * Y ω ∧ ∀ y ∈ G, T y ω ≤ a * Y ω := by
  classical
  let z := (1:ℝ)⁻¹ • (fun ω => |Z ω|)
  let q := a⁻¹ • (fun ω => |D ω|)
  let t (y : Vec d) := a⁻¹ • (fun ω => |T y ω|)
  have hz : Bound P A z := abs_bound one_pos hA (by rw [mul_one]; exact hZ)
  have hq : Bound P B q := abs_bound ha hB hD
  have ht (y) : Bound P C (t y) := abs_bound ha hC (hT y)
  have hs := Bound.sum G hG hC (fun y _ => ht y)
  refine ⟨_, (hz.add hq).add hs, ?_⟩
  intro ω
  simp only [Pi.add_apply]
  have hz' : Z ω ≤ z ω := by simpa only [one_mul] using abs_majorized one_pos Z ω
  refine ⟨hz'.trans ((le_add_of_nonneg_right (hq.pos ω)).trans (le_add_of_nonneg_right
    (hs.pos ω))), (abs_majorized ha D ω).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (hz.pos ω)).trans (le_add_of_nonneg_right (hs.pos ω))) ha.le), ?_⟩
  intro y hy
  refine (abs_majorized ha (T y) ω).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (hz.pos ω) (hq.pos ω)))
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun i => t i ω) (fun i _ => (ht i).pos ω) hy

/-- After division by the square root of the disorder, the two defects,
the cell defects and the gauge have a common majorant. It also bounds
the unscaled ellipticities and is fixed before the data are chosen. -/
theorem random_bound (hshell : shellMomentsStmt) (hfields : cutoffFieldsStmt)
    (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1/32 ∧ ∀ w : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : Set.Ioi (0 : ℝ)) (m h : ℤ), 1 ≤ h → (h : ℝ) ≤ γ⁻¹ →
      ∀ (x : Vec d) (G : Finset (Vec d)),
        (∀ y ∈ G, OnGrid (m-1) y ∧ y ∈ cube x (m+w+1)) →
      ∃ Y : ShellSequence d → ℝ, Bound P A Y ∧ (∀ ω, 1 ≤ Y ω) ∧
        let s := effectiveDiffusivity P hP m ν
        ∀ᵐ ω ∂P.toMeasure,
          derivativeSize hP ν m h (cube x (m+w+1)) ω ≤ ENNReal.ofReal (Real.sqrt γ * Y ω) ∧
          ∀ b : Bool, ellipticity ν m (m+w+1) x b s ω ≤ Y ω ∧
            defect ν m (m+w) x b s ω ≤ Real.sqrt γ * Y ω ∧
            ∀ y ∈ G, defect ν m (m+2) y b s ω ≤ Real.sqrt γ * Y ω := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨H, η, hH, hη, _, h₁⟩ := hshell d cstar hd hc
  obtain ⟨C, δ, hC, hδ, hδ', h₂⟩ := hfields d cstar hc hd
  refine ⟨min η δ, lt_min hη hδ, (min_le_right _ _).trans hδ', ?_⟩
  intro w
  obtain ⟨J, hcover⟩ := finite_cover d (w+1)
  let A := C * 3^(d*(w+1)) * 32^4
  let B := C * 3^(d*w) * 32^2
  let D := C * 3^(d*2) * 32^2
  let L := H * Real.sqrt 32
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 < L := by unfold L; positivity
  let K := A+B+J*D
  have hK : 0 < K := by unfold K; positivity
  refine ⟨1 + J*L + (K+K), by positivity, ?_⟩
  intro γ hγ hγ₀ P hP ν m h hh hlen x G hG
  let a := Real.sqrt γ
  have ha : 0 < a := Real.sqrt_pos.mpr hγ
  let s := effectiveDiffusivity P hP m ν
  obtain ⟨S, hS, hcov, hcard⟩ := hcover m x
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hcov hcard
  have hfield := h₂ γ hγ (le_min_iff.mp hγ₀).2 P hP m ν
  have hb (b : Bool) : ∃ Z : ShellSequence d → ℝ, Bound P K Z ∧
      ∀ ω, ellipticity ν m (m+w+1) x b s ω ≤ Z ω ∧
        defect ν m (m+w) x b s ω ≤ a * Z ω ∧
        ∀ y ∈ G, defect ν m (m+2) y b s ω ≤ a * Z ω := by
    refine signed_bound ha hA.le hB.le hD.le G (hcard G hG) _ _ _ ?_ ?_ ?_
    · have he := ((hfield x 32 (by norm_num) b).2.2 (w+1)).1
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at he
      exact he
    · exact ((hfield x 32 (by norm_num) b).2.2 w).2
    · intro y
      have he := ((hfield y 32 (by norm_num) b).2.2 2).2
      rw [Nat.cast_ofNat] at he
      exact he
  choose Z hZ hZe using hb
  let F (z : Vec d) := derivativeSize hP ν m h (cube z (m-1))
  have hF (z : Vec d) (_ : z ∈ S) : Moment P 32 (L*a) (F z) := by
    have hh' := (h₁ γ hγ (le_min_iff.mp hγ₀).1 P hP ν 32 (by norm_num)
      m h (m-1) hh hlen (by omega) z).1
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 32), ← mul_assoc] at hh'
    exact hh'
  obtain ⟨T, hT, hTe⟩ := extended_sum S hS ha hL.le hF
  let Y := ((fun _ : ShellSequence d => (1:ℝ)) + T) + (Z false + Z true)
  have hz ω := add_nonneg ((hZ false).pos ω) ((hZ true).pos ω)
  have hy ω : 1 ≤ Y ω :=
    (le_add_of_nonneg_right (hT.pos ω)).trans (le_add_of_nonneg_right (hz ω))
  refine ⟨Y, ((Bound.one P).add hT).add ((hZ false).add (hZ true)), hy, ?_⟩
  intro σ
  filter_upwards [hTe] with ω hw
  constructor
  · have hm := (Resolvent.killed_openCube_domain x ((3:ℝ)^(m+w+1))).isOpen.measurableSet
    refine (gauge_cover _ (increment_smooth hP ν m h ω).1 hm hcov).trans (hw.trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (hz ω))) ha.le)
  · intro b
    have hzy : Z b ω ≤ Y ω := by
      refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg zero_le_one (hT.pos ω)))
      cases b
      · exact le_add_of_nonneg_right ((hZ true).pos ω)
      · exact le_add_of_nonneg_left ((hZ false).pos ω)
    have hmul := mul_le_mul_of_nonneg_left hzy ha.le
    obtain ⟨h₃, h₄, h₅⟩ := hZe b ω
    exact ⟨h₃.trans hzy, h₄.trans hmul, fun y hy' => (h₅ y hy').trans hmul⟩

end SpontaneousStochasticity.BlockExpansion.AffineGroup
