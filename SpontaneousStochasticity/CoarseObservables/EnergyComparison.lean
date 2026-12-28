module

public import SpontaneousStochasticity.CoarseObservables.PointwiseBounds
public import Homogenization.CoarseGraining.Definitions
import Homogenization.CoarseGraining.MuAdmissibility
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra
import Mathlib.Basic.Real.Pointwise

/-! # Comparison of the minimized doubled energies -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization MeasureTheory
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open scoped Pointwise

variable {d : ℕ}

private theorem coarse_volumeAverage_mono {U : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : IntegrableOn f U) (hg : IntegrableOn g U)
    (h : f ≤ᵐ[volumeMeasureOn U] g) :
    volumeAverage U f ≤ volumeAverage U g :=
  mul_le_mul_of_nonneg_left (integral_mono_ae hf hg h) (by positivity)

private theorem coarse_volumeAverage_mul {U : Set (Vec d)} (t : ℝ) (f : Vec d → ℝ) :
    volumeAverage U (fun x => t * f x) = t * volumeAverage U f := by
  unfold volumeAverage
  rw [integral_const_mul]
  ring

private theorem coarse_const_admissible (U : Set (Vec d)) (P : BlockVec d) :
    IsBlockMuAdmissible U P ⟨fun _ => P.1, fun _ => P.2⟩ := by
  have hp : (fun _ : Vec d => P.1 - P.1) = 0 := by ext x i; simp
  have hq : (fun _ : Vec d => P.2 - P.2) = 0 := by ext x i; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change MemVectorL2 U (fun _ => P.1 - P.1)
    rw [hp]
    exact MemLp.zero
  · change IsPotentialZeroTraceOn U (fun _ => P.1 - P.1)
    rw [hp]
    exact isPotentialZeroTraceOn_zero
  · change MemVectorL2 U (fun _ => P.2 - P.2)
    rw [hq]
    exact MemLp.zero
  · change IsSolenoidalZeroNormalTraceOn U (fun _ => P.2 - P.2)
    rw [hq]
    exact isSolenoidalZeroNormalTraceOn_zero

private theorem coarse_value_bddBelow {U : Set (Vec d)} {a : CoeffField d}
    (h : ∀ᵐ x ∂volumeMeasureOn U, ∀ P : BlockVec d,
      0 ≤ blockVecDot P (blockMatVecMul (blockMatrixOfCoeff (a x)) P))
    (P : BlockVec d) :
    BddBelow (muValueSet U P a) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, _, rfl⟩
  have hAE : 0 ≤ᵐ[volumeMeasureOn U] blockEnergyDensity a X := by
    filter_upwards [h] with x hx
    exact mul_nonneg (by norm_num) (hx (X.eval x))
  exact mul_nonneg (by positivity) (integral_nonneg_of_ae hAE)

private theorem coarse_mu_le_mul_mu {U : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn U)]
    {a b : CoeffField d} {lamA LamA lamB LamB t : ℝ}
    (ha : IsEllipticFieldOn lamA LamA U a) (hb : IsEllipticFieldOn lamB LamB U b)
    (ht : 0 ≤ t) (P : BlockVec d) (hbdd : BddBelow (muValueSet U P a))
    (h : ∀ᵐ x ∂volumeMeasureOn U, ∀ Y : BlockVec d,
      blockVecDot Y (blockMatVecMul (blockMatrixOfCoeff (a x)) Y) ≤
        t * blockVecDot Y (blockMatVecMul (blockMatrixOfCoeff (b x)) Y)) :
    Mu U P a ≤ t * Mu U P b := by
  change sInf (muValueSet U P a) ≤ t • sInf (muValueSet U P b)
  rw [← Real.sInf_smul_of_nonneg ht]
  apply le_csInf ((muValueSet_nonempty U P b).smul_set)
  rintro r ⟨u, ⟨X, hX, rfl⟩, rfl⟩
  have haInt := blockEnergyDensity_integrableOn_of_memBlockL2_of_isEllipticFieldOn
    hX.memBlockL2_eval ha
  have hbInt := blockEnergyDensity_integrableOn_of_memBlockL2_of_isEllipticFieldOn
    hX.memBlockL2_eval hb
  have hAE : blockEnergyDensity a X ≤ᵐ[volumeMeasureOn U] fun x => t * blockEnergyDensity b X x := by
    filter_upwards [h] with x hx
    have hh := mul_le_mul_of_nonneg_left (hx (X.eval x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact hh.trans_eq (by unfold blockEnergyDensity blockCoeffField; ring)
  calc
    _ ≤ volumeAverage U (blockEnergyDensity a X) := csInf_le hbdd (muValueSet_mem hX)
    _ ≤ volumeAverage U (fun x => t * blockEnergyDensity b X x) :=
      coarse_volumeAverage_mono haInt (hbInt.const_mul t) hAE
    _ = _ := coarse_volumeAverage_mul t _

private theorem coarse_mu_le_constant {U : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn U)]
    {a : CoeffField d} {lam Lam C : ℝ}
    (ha : IsEllipticFieldOn lam Lam U a) (hvol : (volume U).toReal ≠ 0)
    (P : BlockVec d) (hbdd : BddBelow (muValueSet U P a))
    (h : ∀ᵐ x ∂volumeMeasureOn U,
      blockVecDot P (blockMatVecMul (blockMatrixOfCoeff (a x)) P) ≤ C) :
    Mu U P a ≤ C / 2 := by
  let X : BlockState d := ⟨fun _ => P.1, fun _ => P.2⟩
  have hX : IsBlockMuAdmissible U P X := coarse_const_admissible U P
  have hInt := blockEnergyDensity_integrableOn_of_memBlockL2_of_isEllipticFieldOn
    hX.memBlockL2_eval ha
  have hAE : blockEnergyDensity a X ≤ᵐ[volumeMeasureOn U] fun _ => C / 2 := by
    filter_upwards [h] with x hx
    have he : blockEnergyDensity a X x =
        (1 / 2 : ℝ) * blockVecDot P (blockMatVecMul (blockMatrixOfCoeff (a x)) P) :=
      rfl
    rw [he]
    linarith only [hx]
  calc
    _ ≤ volumeAverage U (blockEnergyDensity a X) := csInf_le hbdd (muValueSet_mem hX)
    _ ≤ volumeAverage U (fun _ => C / 2) :=
      coarse_volumeAverage_mono hInt (integrable_const _) hAE
    _ = _ := volumeAverage_const hvol

/-- A common local Lipschitz bound for the minimized energies, independent of
the domain and hence of the depth of any descendant cube. -/
theorem cutoff_Mu_sub_le (nu : ℝ) (hnu : 0 < nu) (K : ℝ) (hK : 0 ≤ K) :
    ∃ L > (0 : ℝ), ∀ (U : Set (Vec d)) [IsFiniteMeasure (volumeMeasureOn U)],
      (volume U).toReal ≠ 0 →
      ∀ (k₁ k₂ : CoeffField d) (lam₁ Lam₁ lam₂ Lam₂ ε : ℝ),
      let a₁ : CoeffField d := fun x => nu • (1 : Mat d) + k₁ x
      let a₂ : CoeffField d := fun x => nu • (1 : Mat d) + k₂ x
      IsEllipticFieldOn lam₁ Lam₁ U a₁ → IsEllipticFieldOn lam₂ Lam₂ U a₂ →
      0 ≤ ε →
      (∀ᵐ x ∂volumeMeasureOn U, matTranspose (k₁ x) = -k₁ x ∧
        matTranspose (k₂ x) = -k₂ x ∧ matrixOperatorNorm (k₁ x) ≤ K ∧
        matrixOperatorNorm (k₂ x) ≤ K ∧ matrixOperatorNorm (k₁ x - k₂ x) ≤ ε) →
      ∀ P : BlockVec d, |Mu U P a₁ - Mu U P a₂| ≤ L * ε * blockVecDot P P := by
  obtain ⟨c, C, hc, hC, hbounds⟩ := cutoff_block_quadratic_bounds (d := d) nu hnu K
  let D := nu⁻¹ * (1 + 2 * K)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D / c * (C / 2), mul_pos (div_pos hD hc) (by positivity), ?_⟩
  intro U inst hvol k₁ k₂ lam₁ Lam₁ lam₂ Lam₂ ε a₁ a₂ ha hb hε hk P
  let A (a : CoeffField d) (x : Vec d) (Y : BlockVec d) : ℝ :=
    blockVecDot Y (blockMatVecMul (blockMatrixOfCoeff (a x)) Y)
  let t := D / c * ε
  have ht : 0 ≤ t := mul_nonneg (div_nonneg hD.le hc.le) hε
  have hY (Y : BlockVec d) : 0 ≤ blockVecDot Y Y :=
    add_nonneg (vecNormSq_nonneg Y.1) (vecNormSq_nonneg Y.2)
  have hA : ∀ᵐ x ∂volumeMeasureOn U, ∀ Y : BlockVec d,
      (c * blockVecDot Y Y ≤ A a₁ x Y ∧ A a₁ x Y ≤ C * blockVecDot Y Y) ∧
      (c * blockVecDot Y Y ≤ A a₂ x Y ∧ A a₂ x Y ≤ C * blockVecDot Y Y) ∧
      |A a₁ x Y - A a₂ x Y| ≤ D * ε * blockVecDot Y Y := by
    filter_upwards [hk] with x hx Y
    obtain ⟨hs₁, hs₂, h₁, h₂, hδ⟩ := hx
    obtain ⟨p, q⟩ := Y
    refine ⟨hbounds _ hs₁ h₁ p q, hbounds _ hs₂ h₂ p q, ?_⟩
    exact (cutoff_block_quadratic_sub_le nu hnu K _ _ hs₁ hs₂ h₁ h₂ p q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hD.le) (hY (p, q)))
  have hbdd₁ := coarse_value_bddBelow
    (hA.mono fun _ hx Y => (mul_nonneg hc.le (hY Y)).trans (hx Y).1.1) P
  have hbdd₂ := coarse_value_bddBelow
    (hA.mono fun _ hx Y => (mul_nonneg hc.le (hY Y)).trans (hx Y).2.1.1) P
  have hupper₁ := coarse_mu_le_constant ha hvol P hbdd₁ (hA.mono fun _ hx => (hx P).1.2)
  have hupper₂ := coarse_mu_le_constant hb hvol P hbdd₂ (hA.mono fun _ hx => (hx P).2.1.2)
  have htc : t * c = D * ε := by dsimp [t]; field_simp
  have hmul₁ := coarse_mu_le_mul_mu ha hb (by positivity : 0 ≤ 1 + t) P hbdd₁
    (hA.mono fun x hx Y => by
      have hh := mul_le_mul_of_nonneg_left (hx Y).2.1.1 ht
      rw [← mul_assoc, htc] at hh
      linarith only [(abs_le.1 (hx Y).2.2).2, hh,
        show (1 + t) * A a₂ x Y = A a₂ x Y + t * A a₂ x Y by ring])
  have hmul₂ := coarse_mu_le_mul_mu hb ha (by positivity : 0 ≤ 1 + t) P hbdd₂
    (hA.mono fun x hx Y => by
      have hh := mul_le_mul_of_nonneg_left (hx Y).1.1 ht
      rw [← mul_assoc, htc] at hh
      linarith only [(abs_le.1 (hx Y).2.2).1, hh,
        show (1 + t) * A a₁ x Y = A a₁ x Y + t * A a₁ x Y by ring])
  have hu₁ := mul_le_mul_of_nonneg_left hupper₁ ht
  have hu₂ := mul_le_mul_of_nonneg_left hupper₂ ht
  have hfactor : t * (C * blockVecDot P P / 2) =
      D / c * (C / 2) * ε * blockVecDot P P := by dsimp [t]; ring
  rw [← hfactor, abs_le]
  constructor <;> linarith only [hmul₁, hmul₂, hu₁, hu₂,
    show (1 + t) * Mu U P a₁ = Mu U P a₁ + t * Mu U P a₁ by ring,
    show (1 + t) * Mu U P a₂ = Mu U P a₂ + t * Mu U P a₂ by ring]

end SpontaneousStochasticity.CoarseObservables
