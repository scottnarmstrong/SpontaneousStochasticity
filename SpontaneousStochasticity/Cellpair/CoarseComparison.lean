module

public import SpontaneousStochasticity.Cellpair.Cost
public import SpontaneousStochasticity.Cellpair.ViscousDensity
import SpontaneousStochasticity.Cellpair.DoubledDensity
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit

/-! # Pointwise density comparisons pass to the coarse matrices and costs -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence

private theorem cellpair_doubled_admissible_memLp {d : ℕ} {U : Domain d}
    {X : DoubledField d} {P : BlockVec d} (hX : IsDoubledMuAdmissible U P X) :
    MemVectorL2 (U : Set (Vec d)) X.potential ∧ MemVectorL2 (U : Set (Vec d)) X.flux := by
  constructor
  · have h := hX.1.1.add (memLp_const P.1)
    have heq : (fun x => X.potential x - P.1) + (fun _ => P.1) = X.potential := by
      funext x
      exact sub_add_cancel _ _
    rwa [heq] at h
  · have h := hX.2.1.add (memLp_const P.2)
    have heq : (fun x => X.flux x - P.2) + (fun _ => P.2) = X.flux := by
      funext x
      exact sub_add_cancel _ _
    rwa [heq] at h

/-- An almost-everywhere upper bound between doubled densities passes
through minimization over the common affine competitor class. -/
theorem cellpair_coarse_quadratic_le_of_ae {d : ℕ} {U : Domain d}
    {a b : CoeffOn U} {C : ℝ}
    (h : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), ∀ P : BlockVec d,
      blockVecDot P (blockMatVecMul (blockMatrixField a x) P) ≤
        C * blockVecDot P (blockMatVecMul (blockMatrixField b x) P)) (P : BlockVec d) :
    blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) ≤
      C * blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U b) P) := by
  obtain ⟨_, _, _, ha⟩ := exists_cellpair_minimum_quadratic U a P
  obtain ⟨X, hX, hb, _⟩ := exists_cellpair_minimum_quadratic U b P
  obtain ⟨hp, hq⟩ := cellpair_doubled_admissible_memLp hX
  have hai := integrableOn_doubledBlockPairingIntegrand a hp hq hp hq
  have hbi := integrableOn_doubledBlockPairingIntegrand b hp hq hp hq
  refine (ha X hX).trans ?_
  rw [hb]
  unfold Book.Ch02.average
  simp only [mul_left_comm C, ← integral_const_mul C]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ENNReal.toReal_nonneg)
  exact integral_mono_ae hai (hbi.const_mul C) (h.mono fun x hx => hx (X.eval x))

/-- The same comparison factor passes to the pure-current cost. -/
theorem cellpair_cost_le_of_ae {d : ℕ} [NeZero d] {U : Domain d}
    {a b : CoeffOn U} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), ∀ P : BlockVec d,
      blockVecDot P (blockMatVecMul (blockMatrixField a x) P) ≤
        C * blockVecDot P (blockMatVecMul (blockMatrixField b x) P)) :
    matrixNorm (Book.Ch02.sigmaStarInvCoarse U a) ≤
      C * matrixNorm (Book.Ch02.sigmaStarInvCoarse U b) := by
  obtain ⟨u, hu, he⟩ := (isGreatest_cellpair_pure_current U a).1
  rw [he]
  refine (cellpair_coarse_quadratic_le_of_ae h (0, u.toVec)).trans ?_
  exact mul_le_mul_of_nonneg_left ((isGreatest_cellpair_pure_current U b).2 ⟨u, hu, rfl⟩) hC

private theorem cellpair_viscosity_ae_compare {d : ℕ} {U : Domain d} {a b : CoeffOn U}
    {ν ν' : ℝ} (hν' : 0 < ν') (hlow : ν' / 2 ≤ ν) (hhigh : ν ≤ ν')
    {k : CoeffField d}
    (hk : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), matTranspose (k x) = -k x)
    (ha : a.toCoeffField =ᵐ[volumeMeasureOn (U : Set (Vec d))] fun x => ν • (1 : Mat d) + k x)
    (hb : b.toCoeffField =ᵐ[volumeMeasureOn (U : Set (Vec d))] fun x => ν' • (1 : Mat d) + k x) :
    ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), ∀ P : BlockVec d,
      (blockVecDot P (blockMatVecMul (blockMatrixField a x) P) ≤
        2 * blockVecDot P (blockMatVecMul (blockMatrixField b x) P)) ∧
      (blockVecDot P (blockMatVecMul (blockMatrixField b x) P) ≤
        2 * blockVecDot P (blockMatVecMul (blockMatrixField a x) P)) := by
  filter_upwards [hk, ha, hb] with x hsk hax hbx
  rintro ⟨p, q⟩
  change (blockVecDot (p, q) (blockMatVecMul (blockMatrixOfCoeff (a.toCoeffField x)) (p, q)) ≤
      2 * blockVecDot (p, q) (blockMatVecMul (blockMatrixOfCoeff (b.toCoeffField x)) (p, q))) ∧
    (blockVecDot (p, q) (blockMatVecMul (blockMatrixOfCoeff (b.toCoeffField x)) (p, q)) ≤
      2 * blockVecDot (p, q) (blockMatVecMul (blockMatrixOfCoeff (a.toCoeffField x)) (p, q)))
  rw [hax, hbx]
  exact cellpair_viscous_quadratic_compare hν' hlow hhigh hsk p q

/-- The two coarse quadratic forms and costs compare in both directions
with factor two whenever the viscosities are within the source interval. -/
theorem cellpair_coarse_cost_compare_viscosity {d : ℕ} [NeZero d]
    {U : Domain d} {a b : CoeffOn U}
    {ν ν' : ℝ} (hν' : 0 < ν') (hlow : ν' / 2 ≤ ν) (hhigh : ν ≤ ν')
    {k : CoeffField d}
    (hk : ∀ᵐ x ∂volumeMeasureOn (U : Set (Vec d)), matTranspose (k x) = -k x)
    (ha : a.toCoeffField =ᵐ[volumeMeasureOn (U : Set (Vec d))] fun x => ν • (1 : Mat d) + k x)
    (hb : b.toCoeffField =ᵐ[volumeMeasureOn (U : Set (Vec d))] fun x => ν' • (1 : Mat d) + k x) :
    (∀ P : BlockVec d,
      (blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P) ≤
        2 * blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U b) P)) ∧
      (blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U b) P) ≤
        2 * blockVecDot P (blockMatVecMul (Book.Ch02.coarseBlockMatrix U a) P))) ∧
    (matrixNorm (Book.Ch02.sigmaStarInvCoarse U a) ≤
      2 * matrixNorm (Book.Ch02.sigmaStarInvCoarse U b)) ∧
    (matrixNorm (Book.Ch02.sigmaStarInvCoarse U b) ≤
      2 * matrixNorm (Book.Ch02.sigmaStarInvCoarse U a)) := by
  have h := cellpair_viscosity_ae_compare hν' hlow hhigh hk ha hb
  have h₁ := h.mono fun _ hx P => (hx P).1
  have h₂ := h.mono fun _ hx P => (hx P).2
  exact ⟨fun P => ⟨cellpair_coarse_quadratic_le_of_ae h₁ P,
    cellpair_coarse_quadratic_le_of_ae h₂ P⟩,
    cellpair_cost_le_of_ae (by norm_num) h₁, cellpair_cost_le_of_ae (by norm_num) h₂⟩

end SpontaneousStochasticity.Cellpair
