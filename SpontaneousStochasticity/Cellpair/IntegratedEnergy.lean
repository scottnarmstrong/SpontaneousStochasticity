module

public import Homogenization.Book.Ch02.DoubledResponse
import SpontaneousStochasticity.Cellpair.SwapDuality
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.LocalizationBasicSplit

/-! # Integral inequalities for the doubled energy -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence

/-- The swapped pairing is bounded by the geometric mean of the unhalved
energies. Each field has square-integrable potential and current components. -/
theorem abs_integral_cellpair_swap_le {d : ℕ} (U : Domain d) (a : CoeffOn U)
    (X Y : DoubledField d)
    (hXp : MemVectorL2 (U : Set (Vec d)) X.potential)
    (hXq : MemVectorL2 (U : Set (Vec d)) X.flux)
    (hYp : MemVectorL2 (U : Set (Vec d)) Y.potential)
    (hYq : MemVectorL2 (U : Set (Vec d)) Y.flux) :
    |∫ x in (U : Set (Vec d)), blockVecDot (X.eval x) (Y.eval x).swap| ≤
      Real.sqrt (∫ x in (U : Set (Vec d)), doubledBlockPairingIntegrand U a X X x) *
      Real.sqrt (∫ x in (U : Set (Vec d)), doubledBlockPairingIntegrand U a Y Y x) := by
  let μ := volumeMeasureOn (U : Set (Vec d))
  let EX := doubledBlockPairingIntegrand U a X X
  let EY := doubledBlockPairingIntegrand U a Y Y
  let f := fun x => Real.sqrt (EX x)
  let g := fun x => Real.sqrt (EY x)
  have heX : Integrable EX μ := integrableOn_doubledBlockPairingIntegrand a hXp hXq hXp hXq
  have heY : Integrable EY μ := integrableOn_doubledBlockPairingIntegrand a hYp hYq hYp hYq
  have hnon (Z : DoubledField d) :
      0 ≤ᵐ[μ] doubledBlockPairingIntegrand U a Z Z :=
    a.aeElliptic.mono fun x hx => blockMatrixOfCoeff_quadratic_nonneg hx (Z.eval x)
  have hsqX : (fun x => f x ^ 2) =ᵐ[μ] EX :=
    (hnon X).mono fun _ hx => Real.sq_sqrt hx
  have hsqY : (fun x => g x ^ 2) =ᵐ[μ] EY :=
    (hnon Y).mono fun _ hx => Real.sq_sqrt hx
  have hf : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable heX.aestronglyMeasurable)).mpr
      (heX.congr hsqX.symm)
  have hg : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable heY.aestronglyMeasurable)).mpr
      (heY.congr hsqY.symm)
  have hpoint : (fun x => |blockVecDot (X.eval x) (Y.eval x).swap|) ≤ᵐ[μ]
      (fun x => f x * g x) :=
    a.aeElliptic.mono fun x hx => abs_cellpair_swap_le hx (X.eval x) (Y.eval x)
  have hp (F G : Vec d → Vec d)
      (hF : MemVectorL2 (U : Set (Vec d)) F) (hG : MemVectorL2 (U : Set (Vec d)) G) :
      Integrable (fun x => vecDot (F x) (G x)) μ :=
    integrable_finsetSum _ (fun i _ => (hF.eval i).integrable_mul (hG.eval i))
  have hs : Integrable (fun x => blockVecDot (X.eval x) (Y.eval x).swap) μ :=
    (hp X.potential Y.flux hXp hYq).add (hp X.flux Y.potential hXq hYp)
  have hHolder : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hHolder
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (EX x))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (EY x))
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  simp only [Real.rpow_two] at h
  change (∫ x, f x * g x ∂μ) ≤
    Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) at h
  rw [integral_congr_ae hsqX, integral_congr_ae hsqY] at h
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae hs.abs (hf.integrable_mul hg) hpoint).trans h)

end SpontaneousStochasticity.Cellpair
