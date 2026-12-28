module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Relaxation.Comparison
import SpontaneousStochasticity.CurrentResults.Relaxation.Viscosity
import Mathlib.Data.EReal.Operations

/-! # The relaxed energy and the residual supremum in Proposition 10.5 -/

public section

namespace SpontaneousStochasticity.CurrentResults.Relaxation

open Filter Homogenization Yaglom
open scoped ENNReal Topology

private theorem finite_of_cost_eq {a b : ℝ} {S Φ : ℝ≥0∞}
    (h : ENNReal.ofReal a + S = ENNReal.ofReal b + 2 * Φ) (hΦ : Φ < ⊤) :
    S < ⊤ := by
  refine lt_of_le_of_lt (show S ≤ ENNReal.ofReal a + S from le_add_left le_rfl) ?_
  rw [h]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top (by norm_num) hΦ⟩

private theorem remove_mass {a b c : ℝ} {S Φ : ℝ≥0∞}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a = b + 2 * c)
    (h : ENNReal.ofReal a + S = ENNReal.ofReal b + 2 * Φ) :
    (Φ : EReal) = (c : EReal) + ((1 / 2 : ℝ) : EReal) * S := by
  by_cases hΦ : Φ = ⊤
  · have hS : S = ⊤ := by simpa [hΦ] using h
    rw [hΦ, hS, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (by norm_num),
      EReal.coe_add_top]
  have hS := (finite_of_cost_eq h (lt_top_iff_ne_top.mpr hΦ)).ne
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hS,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) hΦ),
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at ht
  rw [← EReal.coe_ennreal_toReal hΦ, ← EReal.coe_ennreal_toReal hS, ← EReal.coe_mul,
    ← EReal.coe_add]
  exact congrArg (fun r : ℝ => (r : EReal)) (by linarith only [he, ht])

private theorem load_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam : PosReal) (u w : E) :
    lam.1⁻¹ * ‖lam.1 • u + w‖ ^ 2 =
      lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2 + 2 * inner ℝ u w := by
  rw [norm_add_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hl := lam.2
  field_simp
  ring

variable {d : ℕ} [NeZero d] {γ : ℝ} {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32}
  {k : OmegaReg d γ} {M : ℕ+} {lam : PosReal}

local notation "Ω" => triadicCube d M
local notation "H" => ScalarL2 (Ω : Set (Vec d))
local notation "V" => HilbertVectorL2 (Ω : Set (Vec d))

private theorem fixed_load_cost (hres : loadsResidualsStmt) (hd : 2 ≤ d)
    {p : H} {S : ℝ≥0∞} {ν : ℕ → PosReal} {t : ℕ → DirichletTrial Ω} {b : ℕ → V}
    (ht : ∀ n, load lam (t n) = p ∧ HasResidual hg k (ν n) (t n) (b n))
    (hb : Tendsto (fun n => ENNReal.ofReal (‖b n‖ ^ 2)) atTop (𝓝 S)) :
    Tendsto (fun n => trialCost hg k lam (ν n) (t n)) atTop
      (𝓝 (ENNReal.ofReal (lam.1⁻¹ * ‖p‖ ^ 2) + S)) := by
  refine (tendsto_const_nhds.add hb).congr fun n => ?_
  obtain ⟨_, _, _, hcost, _⟩ := hres d hd γ hg k M lam (ν n)
  rw [(hcost _ _ (ht n).2).2, (ht n).1, ENNReal.ofReal_add
    (mul_nonneg (inv_nonneg.mpr lam.2.le) (sq_nonneg _)) (sq_nonneg _)]

/-- Proposition 10.5, Step 3. Comparing costs before subtracting the mass
retains the infinite case. Recovery keeps the load at every index. -/
theorem relaxed_identity (hres : loadsResidualsStmt) (hd : 2 ≤ d)
    {u w : H} {S : ℝ≥0∞}
    (steps : ∀ ν : ℕ → PosReal, Tendsto (fun n => (ν n).1) atTop (𝓝 0) →
      let p := lam.1 • u + w
      (∀ t : ℕ → DirichletTrial Ω, WeakTrialLimit t u w →
        ENNReal.ofReal (lam.1⁻¹ * ‖p‖ ^ 2) + S ≤
          liminf (fun n => trialCost hg k lam (ν n) (t n)) atTop) ∧
      (S < ⊤ → ∃ (t : ℕ → DirichletTrial Ω) (b : ℕ → V),
        (∀ n, load lam (t n) = p ∧ HasResidual hg k (ν n) (t n) (b n)) ∧
        Tendsto (fun n => potential (t n)) atTop (𝓝 u) ∧
        Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w) ∧
        Tendsto (fun n => ENNReal.ofReal (‖b n‖ ^ 2)) atTop (𝓝 S))) :
    let Φ := currentRelaxation (Q := Ω) hg k u w
    (Φ : EReal) = (inner ℝ u w : EReal) + ((1 / 2 : ℝ) : EReal) * S ∧
    ∀ ν : ℕ → PosReal, Tendsto (fun n => (ν n).1) atTop (𝓝 0) →
      let cost := ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2) + 2 * Φ
      (∀ t : ℕ → DirichletTrial Ω, WeakTrialLimit t u w →
        cost ≤ liminf (fun n => trialCost hg k lam (ν n) (t n)) atTop) ∧
      (Φ < ⊤ → ∃ t : ℕ → DirichletTrial Ω,
        (∀ n, load lam (t n) = lam.1 • u + w) ∧
        Tendsto (fun n => potential (t n)) atTop (𝓝 u) ∧
        Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w) ∧
        Tendsto (fun n => trialCost hg k lam (ν n) (t n)) atTop (𝓝 cost)) := by
  intro Φ
  have heq : ENNReal.ofReal (lam.1⁻¹ * ‖lam.1 • u + w‖ ^ 2) + S =
      ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2) + 2 * Φ := by
    apply le_antisymm
    · exact le_relaxed_cost (Q := Ω) (Resolvent.killed_openCube_domain 0 ((3 : ℝ) ^ M.val))
        fun ν hν => (steps ν hν).1
    by_cases hS : S = ⊤
    · simp [hS]
    obtain ⟨t, b, ht, hv, hw, hb⟩ :=
      (steps errorTerm errorTerm_tendsto).2 (lt_top_iff_ne_top.mpr hS)
    exact relaxed_cost_le errorTerm_tendsto hv hw (fixed_load_cost hres hd ht hb)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, lt_top_iff_ne_top.mpr hS⟩)
  have hl := lam.2
  refine ⟨remove_mass (by positivity) (by positivity) (load_identity lam u w) heq, ?_⟩
  intro ν hν cost
  unfold cost
  rw [← heq]
  refine ⟨(steps ν hν).1, fun hΦ => ?_⟩
  obtain ⟨t, b, ht, hv, hw, hb⟩ := (steps ν hν).2 (finite_of_cost_eq heq hΦ)
  exact ⟨t, fun n => (ht n).1, hv, hw, fixed_load_cost hres hd ht hb⟩

end SpontaneousStochasticity.CurrentResults.Relaxation
