module

public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Data
import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Split

/-! # The mixed terms and the signed quadratic term -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

variable {m h : ℤ} {ν : Set.Ioi (0 : ℝ)} {a : Bool} {e : Vec d} {he : Book.Ch02.vecNorm e = 1}
  {R L D E T B : ℝ} {ψ : Vec d → ℝ}

private lemma sign_slope (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (a : Bool) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    ∀ᵐ ω ∂P.toMeasure, ∀ i, (slope hP ν m h a e he ω).toVec i =
      orientation a * (slope hP ν m h false e he ω).toVec i := by
  have heq : slope hP ν m h a e he = orientation a • slope hP ν m h false e he := by
    unfold slope
    rw [smul_smul, show orientation false = 1 by rfl, mul_neg_one]
  rw [heq]
  filter_upwards [Lp.coeFn_smul (orientation a) (slope hP ν m h false e he)] with ω hw
  intro i
  rw [hw]
  rfl

private lemma split_ae (hp : Test m B ψ)
    (u : Side hP ν m h R e he false L D E T) (v : Side hP ν m h R e he a L D E T) :
    let w := fun b => diff hP ν m h b e
    let r := fun b => residual hP ν m h b e he
    let q := slope hP ν m h false e he
    ∀ᵐ ω ∂P.toMeasure, product m ν ψ (w false) (w a) ω -
      orientation a * frozen hP ν m a ψ q ω =
      product m ν ψ (r false) (w a) ω + product m ν ψ (w false) (r a) ω -
        product m ν ψ (r false) (r a) ω := by
  intro w r q
  filter_upwards [ae_all_iff.mpr u.axes, ae_all_iff.mpr v.axes,
    u.change.mem, v.change.mem, u.error.mem, v.error.mem, sign_slope hP ν m h a e he]
    with ω hu hv h₁ h₂ h₃ h₄ hq
  refine split_product hp ν.1 (orientation a) (q ω).toVec
    (fun i => basisField hP ν m false i ω) (fun i => basisField hP ν m a i ω)
    hu hv h₁ h₂ h₃ h₄ ?_ ?_
  · funext x
    simp only [Pi.sub_apply, w, r, residual, sub_sub_cancel, q]
  · funext x
    simp only [Pi.sub_apply, w, r, residual, sub_sub_cancel, hq, q]

/-- The quadratic deviation is a sum of the three local errors. The choice
of orientation changes the leading sign and the factor on the error. -/
private lemma quadratic (hs : stationaryGradientsStmt)
    (hp : Test m B ψ) (hc : Score hP ν m R ψ)
    (hD : 0 < D) (hE : 0 < E)
    (u : Side hP ν m h R e he false L D E T) (v : Side hP ν m h R e he a L D E T) :
    let W := fun b => delta hP ν m h b e
    let U := fun b => full hP ν m b e
    let K := cost d B * (effectiveDiffusivity P hP m ν : ℝ)
    let X := factor hP ν m R a
    let A := D * Real.sqrt (γ * h)
    let Z := E * Real.sqrt γ
    ν.1 * |⟪W false,W a⟫_ℝ - orientation a * Compare.comparisonVariance P hP ν m h 0 *
        ⟪U false,U a⟫_ℝ| ≤ K * Z * A * X + K * A * Z * X + K * Z * Z * X := by
  intro W U K X A Z
  let f := product m ν ψ (diff hP ν m h false e) (diff hP ν m h a e)
  let q := slope hP ν m h false e he
  let F := frozen hP ν m a ψ q
  have h₁ := estimate hp hc (by positivity) (by positivity) u.error v.change
  have h₂ := estimate hp hc (by positivity) (by positivity) u.change v.error
  have h₃ := estimate hp hc (by positivity) (by positivity) u.error v.error
  have hb := (Major.three (k := fun ω => f ω - orientation a * F ω)
    h₁ h₂ h₃ (split_ae hp u v)).mean
  have hf : Integrable f P.toMeasure ∧
      (∫ ω, f ω ∂P.toMeasure) = ν.1 * ⟪W false,W a⟫_ℝ :=
    average hP realizes_diff realizes_diff ν hp
  have hF : Integrable F P.toMeasure ∧
      (∫ ω, F ω ∂P.toMeasure) = ‖q‖ ^ 2 * (ν.1 * ⟪U false,U a⟫_ℝ) :=
    frozen_mean hs hP ν hp a he u.new
  have hv : ‖q‖ ^ 2 = Compare.comparisonVariance P hP ν m h 0 := u.variance
  rw [integral_sub hf.1 (hF.1.const_mul _), integral_const_mul, hf.2, hF.2, hv,
    ← mul_assoc (orientation a), mul_left_comm (orientation a * _), ← mul_sub,
    abs_mul, abs_of_pos ν.2] at hb
  exact hb

private lemma mixed (hs : stationaryGradientsStmt)
    (hp : Test m B ψ) (hc : Score hP ν m R ψ)
    (hg : 0 < γ) (hL : 0 < L) (hT : 0 < T)
    (u : Side hP ν m h R e he false L D E T) (v : Side hP ν m h R e he a L D E T) :
    let W := fun b => delta hP ν m h b e
    let U := fun b => full hP ν m b e
    let K := cost d B * (effectiveDiffusivity P hP m ν : ℝ)
    let X := factor hP ν m R a
    let A := T * γ * Real.sqrt h
    ν.1 * |⟪U false,W a⟫_ℝ| ≤ K * L * A * X ∧
    ν.1 * |⟪W false,U a⟫_ℝ| ≤ K * A * L * X := by
  intro W U K X A
  obtain ⟨g,G,sg,rg,hg'⟩ := u.mean
  obtain ⟨k,H,sk,rk,hk⟩ := v.mean
  constructor
  · have hb := (estimate hp hc hL.le (by positivity) u.old sk).mean
    have hu : Realizes (U false) (gradient hP ν m false e) := realizes_full
    rw [(average hP hu rk ν hp).2, abs_mul, abs_of_pos ν.2, real_inner_comm,
      hk (U false) (old_full hs), real_inner_comm] at hb
    exact hb
  · have hb := (estimate hp hc (by positivity) hL.le sg v.old).mean
    have hv : Realizes (U a) (gradient hP ν m a e) := realizes_full
    rw [(average hP rg hv ν hp).2, abs_mul, abs_of_pos ν.2, hg' (U a) (old_full hs)] at hb
    exact hb

private lemma combine {K s X γ t n x y z : ℝ} (L D E T : ℝ)
    (hK : 0 < K) (hs : 0 < s) (hX : 0 ≤ X) (hg : 0 < γ) (ht : 1 ≤ t)
    (hx : n * x ≤ K * s * L * (T * γ * Real.sqrt t) * X)
    (hy : n * y ≤ K * s * (T * γ * Real.sqrt t) * L * X)
    (hz : n * z ≤ K * s * (E * Real.sqrt γ) * (D * Real.sqrt (γ*t)) * X +
      K * s * (D * Real.sqrt (γ*t)) * (E * Real.sqrt γ) * X +
      K * s * (E * Real.sqrt γ) * (E * Real.sqrt γ) * X) :
    n * (x+y+z) ≤ K * (2*L*T + 2*D*E + E^2) * γ * Real.sqrt t * s * X := by
  have hh : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
  have hlast : K * s * E^2 * γ * X ≤ K * s * E^2 * γ * X * Real.sqrt t :=
    le_mul_of_one_le_right (by positivity) hh
  rw [Real.sqrt_mul hg.le] at hz
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add hx hy) hz).trans ?_
  calc
    _ = K * (2*L*T) * γ * Real.sqrt t * s * X +
        K * (2*D*E) * (Real.sqrt γ)^2 * Real.sqrt t * s * X +
        K * s * E^2 * (Real.sqrt γ)^2 * X := by ring
    _ ≤ K * (2*L*T) * γ * Real.sqrt t * s * X +
        K * (2*D*E) * γ * Real.sqrt t * s * X +
        K * s * E^2 * γ * X * Real.sqrt t := by
      rw [Real.sq_sqrt hg.le]
      exact add_le_add le_rfl hlast
    _ = _ := by ring

/-- Proposition 5.1, Steps 5 and 6. The mixed and quadratic errors at fixed
data are of order disorder times the square root of the width. -/
lemma products (hs : stationaryGradientsStmt)
    (hp : Test m B ψ) (hc : Score hP ν m R ψ)
    (hg : 0 < γ) (hh : 1 ≤ h) (hL : 0 < L) (hD : 0 < D) (hE : 0 < E) (hT : 0 < T)
    (u : Side hP ν m h R e he false L D E T) (v : Side hP ν m h R e he a L D E T) :
    let W := fun b => delta hP ν m h b e
    let U := fun b => full hP ν m b e
    let μ := Compare.comparisonVariance P hP ν m h 0
    ν.1 * (|⟪U false,W a⟫_ℝ| + |⟪W false,U a⟫_ℝ| +
      |⟪W false,W a⟫_ℝ - orientation a * μ * ⟪U false,U a⟫_ℝ|) ≤
      cost d B * (2*L*T + 2*D*E + E^2) * γ * Real.sqrt h *
        (effectiveDiffusivity P hP m ν : ℝ) * factor hP ν m R a := by
  obtain ⟨hx,hy⟩ := mixed hs hp hc hg hL hT u v
  have ht := hp.pos
  exact combine L D E T (by unfold cost; positivity) (effectiveDiffusivity P hP m ν).2
    (by unfold factor; split <;> positivity) hg (by exact_mod_cast hh)
    hx hy (quadratic hs hp hc hD hE u v)

end SpontaneousStochasticity.BlockExpansion.PairingExpansion
