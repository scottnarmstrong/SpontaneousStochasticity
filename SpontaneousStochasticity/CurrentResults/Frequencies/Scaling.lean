module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.Twoform.Poisson

/-! # Homogeneity of the Dirichlet trial estimate -/

public section

namespace SpontaneousStochasticity.CurrentResults.Frequencies

open DivergenceFormProcess.Form Homogenization MeasureTheory TopologicalSpace
open ZeroTraceSobolev Twoform Yaglom TemperedDistribution
open scoped ENNReal Distributions

variable {d : ℕ} {γ : ℝ} {Q : Opens (Vec d)}
variable (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
variable (hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)))

private theorem scale_current (j : CurrentWithDivergence Q) (a : ℝ) :
    ∃ J : CurrentWithDivergence Q, J.1.1 = a • j.1.1 ∧ J.1.2 = a • j.1.2 := by
  let U := (Q : Set (Vec d))
  refine ⟨⟨(a • j.1.1, a • j.1.2), ?_⟩, rfl, rfl⟩
  intro φ
  calc
    _ = a * (∫ x in U, ∑ i : Fin d, j.1.1 x i * fderiv ℝ (⇑φ) x (basisVec i)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a j.1.1] with x hx
      simp only [hx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    _ = a * (∫ x in U, j.1.2 x * φ x) := congrArg (a * ·) (j.2 φ)
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a j.1.2] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

include hQ in
private theorem scale_trial (ν : PosReal) (p : DirichletTrial Q) (a : ℝ) :
    let E := currentEnergy hg k ν p.1.toH1Function p.2
    E < ⊤ ∧ ∃ q : DirichletTrial Q, potential q = a • potential p ∧
      trialCost hg k ⟨1, one_pos⟩ ν q = ENNReal.ofReal
        (a ^ 2 * (‖potential p‖ ^ 2 + ‖p.2.1.2‖ ^ 2 + E.toReal)) := by
  intro E
  obtain ⟨J, hJ, hw⟩ := scale_current p.2 a
  let q : DirichletTrial Q := (a • p.1, J)
  have hv : potential q = a • potential p :=
    H1Function.toScalarL2_smul a p.1.toH1Function
  have hgrad : gradient (ofH10Function q.1) = a • gradient (ofH10Function p.1) := by
    rw [gradient_ofH10Function, gradient_ofH10Function]
    exact H1Function.gradToHilbertVectorL2_smul a p.1.toH1Function
  have hν := ν.2
  unfold E
  rw [twoform_currentEnergy_eq hg k hQ]
  refine ⟨ENNReal.ofReal_lt_top, q, hv, ?_⟩
  rw [trialCost, twoform_currentEnergy_eq hg k hQ, ENNReal.toReal_ofReal (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), hv, hgrad, map_smul,
    show q.2.1.1 = a • p.2.1.1 from hJ, show q.2.1.2 = a • p.2.1.2 from hw, ← smul_sub]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_one, one_mul]
  congr 1
  ring

private theorem scale_extension {p q : DirichletTrial Q} {a s C : ℝ} (ha : 0 ≤ a)
    (hp : potential p = a • potential q) (hq : HasSobolevNormLE s (extendedPotential q) C) :
    HasSobolevNormLE s (extendedPotential p) (C * a) := by
  obtain ⟨u, v, hu, hv, hC⟩ := hq
  have he : extendedPotential p =ᵐ[volume] (fun x => a * extendedPotential q x) := by
    have hh : (⇑(potential p)) =ᵐ[volume.restrict (Q : Set (Vec d))] (a • ⇑(potential q)) := by
      rw [hp]
      exact Lp.coeFn_smul _ _
    filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq Q.isOpen.measurableSet).mp hh] with x hx
    unfold extendedPotential
    rw [hx]
    by_cases h : x ∈ (Q : Set (Vec d)) <;> simp [h]
  refine ⟨(a : ℂ) • u, (a : ℂ) • v, ?_, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (a : ℂ) u, hu,
      (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp he] with x hx hy hz
    change extendedPotential p (WithLp.ofLp x) = a * extendedPotential q (WithLp.ofLp x) at hz
    rw [hx, Pi.smul_apply, smul_eq_mul, hy, hz, Complex.ofReal_mul]
  · let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 2
    change besselPotential _ ℂ s (T ((a : ℂ) • u)) = T ((a : ℂ) • v)
    rw [map_smul, map_smul, map_smul]
    exact congrArg ((a : ℂ) • ·) hv
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, mul_comm C]
    exact mul_le_mul_of_nonneg_left hC ha

include hQ in
/-- Lemma 10.7. Normalizing the full trial gives the homogeneous estimate.
At zero cost the potential itself is zero in L². -/
theorem of_unit_bound (ν : PosReal) {s C : ℝ}
    (hunit : ∀ q : DirichletTrial Q, trialCost hg k ⟨1, one_pos⟩ ν q ≤ 1 →
      HasSobolevNormLE s (extendedPotential q) C) (p : DirichletTrial Q) :
    let E := currentEnergy hg k ν p.1.toH1Function p.2
    E < ⊤ ∧ HasSobolevNormLE s (extendedPotential p)
      (C * Real.sqrt (‖potential p‖ ^ 2 + ‖p.2.1.2‖ ^ 2 + E.toReal)) := by
  intro E
  let B := ‖potential p‖ ^ 2 + ‖p.2.1.2‖ ^ 2 + E.toReal
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨hE, q, hq, hc⟩ := scale_trial hg k hQ ν p (Real.sqrt B)⁻¹
  have hcost : trialCost hg k ⟨1, one_pos⟩ ν q ≤ 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hB]
    change ENNReal.ofReal (B⁻¹ * B) ≤ 1
    rcases eq_or_ne B 0 with hz | hz
    · simp [hz]
    · rw [inv_mul_cancel₀ hz, ENNReal.ofReal_one]
  refine ⟨hE, scale_extension (Real.sqrt_nonneg B) ?_ (hunit q hcost)⟩
  rw [hq]
  rcases hB.eq_or_lt with hz | hz
  · have hzero : potential p = 0 := by
      apply norm_eq_zero.mp
      have h : ‖potential p‖ ^ 2 ≤ B :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
      nlinarith only [hz, h, sq_nonneg ‖potential p‖]
    simp [hzero]
  · exact (smul_inv_smul₀ (Real.sqrt_pos.mpr hz).ne' _).symm

end SpontaneousStochasticity.CurrentResults.Frequencies
