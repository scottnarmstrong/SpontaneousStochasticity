module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.Dirmean.MixedMean
import SpontaneousStochasticity.Compare.Estimates

/-! # The two signed stationary forms and their increments -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

noncomputable abbrev full (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ)
    (a : Bool) (e : Vec d) := stationaryFullGradient P e (correction hP ν m a e)

noncomputable abbrev delta (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (a : Bool) (e : Vec d) := correction hP ν (m+h) a e - correction hP ν m a e

lemma unit_axis (i : Fin d) : Book.Ch02.vecNorm (basisVec i) = 1 := by
  rw [← sq_eq_sq₀ (Book.Ch02.vecNorm_nonneg _) zero_le_one,
    Book.Ch02.vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec, one_pow]

lemma full_inner (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (a b : Bool) (e f : Vec d) :
    ⟪full hP ν m a e, full hP ν m b f⟫_ℝ =
      ∫ ω, ⟪HilbertVec.ofVec e + correction hP ν m a e ω,
        HilbertVec.ofVec f + correction hP ν m b f ω⟫_ℝ ∂P.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_stationaryFullGradient_apply e (correction hP ν m a e),
    ae_stationaryFullGradient_apply f (correction hP ν m b f)] with ω he hf
  exact congrArg₂ (inner ℝ) he hf

/-- The diagonal and mixed forms on a unit vector give the diffusivity and its
signed logarithmic viscosity derivative before division by the diffusivity. -/
lemma forms (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ)
    {e : Vec d} (he : vecNormSq e = 1) :
    DifferentiableAt ℝ (viscosityProfile hP m) ν.1 ∧
    ν.1 * ⟪full hP ν m false e, full hP ν m false e⟫_ℝ =
      (effectiveDiffusivity P hP m ν : ℝ) ∧
    ν.1 * ⟪full hP ν m false e, full hP ν m true e⟫_ℝ = signedDerivative hP m ν := by
  obtain ⟨hd, hen, _⟩ := effectiveDiffusivity_hasDerivAt_energy hP m ν e he
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [full_inner]
    simp_rw [real_inner_self_eq_norm_sq]
    exact hen
  · rw [signedDerivative, derivWithin_of_isOpen isOpen_Ioi ν.2, full_inner]
    exact congrArg (ν.1 * ·) hd.deriv.symm

private lemma diag (hstat : stationaryGradientsStmt) (hP : ShellLaw d γ c P)
    (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (v : Vec d) :
    ν.1 * ⟪full hP ν m false v, full hP ν m false v⟫_ℝ =
      (effectiveDiffusivity P hP m ν : ℝ) * vecNormSq v := by
  rw [full_inner]
  simp_rw [real_inner_self_eq_norm_sq]
  exact ((hstat d γ c P hP m ν false).2 v).2.2.2.2.2.2.2

/-- In either orientation the stationary form on basis vectors is scalar.
The adjoint case uses differentiation and the forward case uses polarization. -/
lemma axis_inner (hstat : stationaryGradientsStmt) (hP : ShellLaw d γ c P)
    (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (a : Bool) {e : Vec d} (he : Book.Ch02.vecNorm e = 1)
    (i j : Fin d) :
    ⟪full hP ν m false (basisVec i), full hP ν m a (basisVec j)⟫_ℝ =
      vecDot (basisVec i) (basisVec j) * ⟪full hP ν m false e, full hP ν m a e⟫_ℝ := by
  have he' : vecNormSq e = 1 := by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, he, one_pow]
  apply mul_left_cancel₀ (ne_of_gt ν.2)
  rw [mul_left_comm]
  cases a with
  | true =>
    rw [(forms hP ν m he').2.2, ← (forms hP ν m (vecNormSq_basisVec i)).2.2,
      full_inner, full_inner, ← mul_left_comm]
    exact congrArg (ν.1 * ·) (Dirmean.dirichlet_stationary_mixed_mean hP m ν _ _
      (vecNormSq_basisVec i) (vecNormSq_basisVec j))
  | false =>
    rw [(forms hP ν m he').2.1]
    have H := diag hstat hP ν m (basisVec i + basisVec j)
    have hl : full hP ν m false (basisVec i + basisVec j) =
        full hP ν m false (basisVec i) + full hP ν m false (basisVec j) :=
      (hstat d γ c P hP m ν false).1.map_add _ _
    rw [hl, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (full hP ν m false (basisVec i)) (full hP ν m false (basisVec j)),
      vecNormSq, vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_comm (basisVec j) (basisVec i)] at H
    have hi := diag hstat hP ν m (basisVec i)
    have hj := diag hstat hP ν m (basisVec j)
    unfold vecNormSq at hi hj
    linarith only [H, hi, hj]

private lemma increment_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u v : E) (r t : ℝ) (hr : 0 < r) :
    |r * ⟪x + u, y + v⟫_ℝ - (1 + t) * (r * ⟪x, y⟫_ℝ)| ≤
      r * (|⟪x,v⟫_ℝ| + |⟪u,y⟫_ℝ| + |⟪u,v⟫_ℝ - t * ⟪x,y⟫_ℝ|) := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    show ∀ a b c d : ℝ, r * (a + b + (c + d)) - (1 + t) * (r * a) =
      r * (b + c + (d - t * a)) by intros; ring, abs_mul, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) hr.le

lemma full_next (ν : Set.Ioi (0 : ℝ)) (m h : ℤ) (a : Bool) (e : Vec d) :
    full hP ν (m+h) a e = full hP ν m a e + delta hP ν m h a e := by
  unfold full stationaryFullGradient delta
  abel

end SpontaneousStochasticity.BlockExpansion.PairingExpansion

namespace SpontaneousStochasticity.BlockExpansion

open PairingExpansion Homogenization

/-- Proposition 5.1. Adding the whole block increases the leading diffusivity
and decreases the leading signed derivative by the same relative variance. -/
theorem addingShells (hp : expansionPairingStmt) : addingShellsStmt := by
  intro d c hc hd R hR
  obtain ⟨C, δ, hC, hδ, hcap, H⟩ := hp d c hc hd R hR
  refine ⟨C, δ, hC, hδ, hcap, ?_⟩
  intro γ hg hs P hP ν m h hlo hup n s μ ρ
  let i : Fin d := ⟨0, by omega⟩
  let e := basisVec i
  have B := H γ hg hs P hP ν m h hlo hup e (unit_axis i)
  obtain ⟨hm, em, dm⟩ := forms hP ν m (vecNormSq_basisVec i)
  obtain ⟨hn, en, dn⟩ := forms hP ν (m+h) (vecNormSq_basisVec i)
  refine ⟨Compare.comparisonVariance_eq_norm_sq hP ν m h 0, hm, hn, (B false).1, ?_, ?_⟩
  · have hb := (B false).2
    simp only [orientation, Bool.false_eq_true, ite_false, one_mul, mul_one] at hb
    unfold n s
    rw [← en, ← em, full_next]
    exact (increment_bound _ _ _ _ _ μ ν.2).trans (by rw [em]; exact hb)
  · have hb := (B true).2
    simp only [orientation, ite_true, neg_one_mul] at hb
    unfold n
    rw [← dn, ← dm, full_next, full_next ν m h true, sub_eq_add_neg]
    exact (increment_bound _ _ _ _ _ (-μ) ν.2).trans hb

end SpontaneousStochasticity.BlockExpansion
