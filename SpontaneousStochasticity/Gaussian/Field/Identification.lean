module

public import SpontaneousStochasticity.Gaussian.Field.Construction
public import SpontaneousStochasticity.Gaussian.Field.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Isonormal identification of shell values and derivatives -/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Elementwise Topology

variable {d : ℕ} {psi : Vec d → ℝ}

/-- The matrix-noise test agrees almost surely with the normalized difference of
the ordered entry noises. -/
theorem matrixNoiseValue_eq_orderedEntries_ae (i k : Fin d) (f : GaussianSpatialL2 d) :
    matrixNoiseValue i k f =ᵐ[noiseLaw (GaussianNoiseIndex d)] fun ω =>
      (isonormalValue (gaussianNoiseBasis d) (gaussianNoiseEntryTest i k f) ω -
        isonormalValue (gaussianNoiseBasis d) (gaussianNoiseEntryTest k i f) ω) / Real.sqrt 2 := by
  let L := isonormalL2 (gaussianNoiseBasis d)
  let X := L (gaussianNoiseEntryTest i k f)
  let Y := L (gaussianNoiseEntryTest k i f)
  change ⇑(L ((1 / Real.sqrt 2) • (gaussianNoiseEntryTest i k f -
      gaussianNoiseEntryTest k i f))) =ᵐ[noiseLaw (GaussianNoiseIndex d)] _
  simp only [map_smul, map_sub]
  filter_upwards [Lp.coeFn_smul (1 / Real.sqrt 2) (X - Y), Lp.coeFn_sub X Y] with ω h₁ h₂
  change (((1 / Real.sqrt 2) • (X - Y)) _) = (X ω - Y ω) / Real.sqrt 2
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, smul_eq_mul, one_div, div_eq_mul_inv, mul_comm]

theorem gaussianShellPartial_eq_matrixPartialTest (hpsi : IsShellProfile d psi) (a : ℝ)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) (i k : Fin d) :
    (fun x => gaussianShellPartial hpsi a s ω x i k) =
      gaussianMatrixPartialTest a i k s ω ∘ profileTranslateLp hpsi := by
  funext x
  simp only [gaussianShellPartial, Function.comp_apply, gaussianMatrixPartialTest_apply,
    real_inner_comm (profileTranslateLp hpsi x)]

/-- Identification of an almost-sure limit of the common subsequence by convergence in measure. -/
theorem gaussianMatrixPartialTest_limit_ae (a : ℝ) (i k : Fin d) (f : GaussianSpatialL2 d)
    {X : (GaussianNoiseIndex d → ℝ) → ℝ}
    (hX : ∀ ω ∈ gaussianSheetGood d, Tendsto (fun n =>
      gaussianMatrixPartialTest a i k (gaussianSheetSubsequencePrefix d n) ω f) atTop (𝓝 (X ω))) :
    X =ᵐ[noiseLaw (GaussianNoiseIndex d)] fun ω => a * matrixNoiseValue i k f ω := by
  apply tendstoInMeasure_ae_unique (u := atTop)
    (f := fun n ω => gaussianMatrixPartialTest a i k (gaussianSheetSubsequencePrefix d n) ω f)
  · apply tendstoInMeasure_of_tendsto_ae
    · exact fun n => (measurable_gaussianMatrixPartialTest a i k
        (gaussianSheetSubsequencePrefix d n) f).aestronglyMeasurable
    · filter_upwards [ae_mem_gaussianSheetGood d] with ω hω
      exact hX ω hω
  · exact (tendstoInMeasure_gaussianMatrixPartialTest a i k f).comp
      (tendsto_gaussianSheetSubsequencePrefix d)

/-- Each point evaluation has the white-noise representation of the Gaussian example. -/
theorem gaussianZeroShellField_apply_ae (hpsi : IsShellProfile d psi) (a : ℝ)
    (x : Vec d) (i k : Fin d) :
    (fun ω => gaussianZeroShellField d a psi ω x i k) =ᵐ[noiseLaw (GaussianNoiseIndex d)]
      fun ω => a * matrixNoiseValue i k (profileTranslateLp hpsi x) ω := by
  apply gaussianMatrixPartialTest_limit_ae
  intro ω hω
  have ht := TendstoLocallyUniformly.tendstoLocallyUniformlyOn (s := Set.univ)
    (tendstoLocallyUniformly_gaussianShellPartial hpsi a hω i k)
  refine Tendsto.congr (fun n => ?_) (ht.tendsto_at (Set.mem_univ x))
  exact congrFun (gaussianShellPartial_eq_matrixPartialTest hpsi a _ ω i k) x

private theorem field_fderiv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : Vec d → E}
    (hf : Differentiable ℝ f) :
    fderiv ℝ (L ∘ f) = fun x => L.comp (fderiv ℝ f x) := by
  funext x
  exact (L.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv

private theorem field_secondFDeriv_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : Vec d → E}
    (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (fderiv ℝ f)) (x v u : Vec d) :
    fderiv ℝ (fderiv ℝ (L ∘ f)) x v u = L (fderiv ℝ (fderiv ℝ f) x v u) := by
  rw [field_fderiv_comp L hf]
  let P := ContinuousLinearMap.compL ℝ (Vec d) E F L
  have h := (P.hasFDerivAt.comp x (hdf x).hasFDerivAt).fderiv
  exact congrArg (fun D : Vec d →L[ℝ] Vec d →L[ℝ] F => D v u) h

private noncomputable def gaussianFieldEntryCLM (i k : Fin d) : Mat d →L[ℝ] ℝ := by
  let L : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.proj i
  let M : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  exact M.comp L

private theorem gaussianEntry_fderiv (j : ShellField d) (x v : Vec d) (i k : Fin d) :
    fderiv ℝ (fun y => j y i k) x v = j.deriv x v i k := by
  have h := ((gaussianFieldEntryCLM i k).hasFDerivAt.comp x (j.hasFDerivAt x)).fderiv
  exact congrArg (fun D : Vec d →L[ℝ] ℝ => D v) h

private theorem gaussianEntry_secondFDeriv (j : ShellField d) (x v u : Vec d) (i k : Fin d) :
    fderiv ℝ (fderiv ℝ (fun y => j y i k)) x v u = j.secondDeriv x v u i k := by
  have hf : Differentiable ℝ j := fun y => (j.hasFDerivAt y).differentiableAt
  have hd : fderiv ℝ j = j.deriv := funext fun y => (j.hasFDerivAt y).fderiv
  have hdf : Differentiable ℝ (fderiv ℝ j) := by
    rw [hd]
    exact fun y => (j.deriv_hasFDerivAt y).differentiableAt
  change fderiv ℝ (fderiv ℝ ((gaussianFieldEntryCLM i k) ∘ j)) x v u = _
  have hh := field_secondFDeriv_comp (gaussianFieldEntryCLM i k) hf hdf x v u
  have he : fderiv ℝ (fderiv ℝ j) x = j.secondDeriv x :=
    (congrArg (fun g : Vec d → Vec d →L[ℝ] Mat d => fderiv ℝ g x) hd).trans
      (j.deriv_hasFDerivAt x).fderiv
  exact hh.trans (congrArg (fun D : Vec d →L[ℝ] Vec d →L[ℝ] Mat d => D v u i k) he)

private theorem fderiv_gaussianSheetSmooth_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : Vec d → E} {F : Vec d → ℝ} (hcp : HasCompactSupport p) (hp : ContDiff ℝ 1 p)
    (hF : LocallyIntegrable F volume) :
    fderiv ℝ (gaussianSheetSmooth p F) = gaussianSheetSmooth (fderiv ℝ p) F :=
  funext fun x => (hasFDerivAt_gaussianSheetSmooth hcp hp hF x).fderiv

/-- The first derivatives of each scalar entry converge locally uniformly on the good set. -/
theorem tendstoLocallyUniformly_gaussianShellPartial_fderiv
    (hpsi : IsShellProfile d psi) (a : ℝ) {ω : GaussianNoiseIndex d → ℝ}
    (hω : ω ∈ gaussianSheetGood d) (i k : Fin d) :
    TendstoLocallyUniformly (fun n => fderiv ℝ (fun x =>
      gaussianShellPartial hpsi a (gaussianSheetSubsequencePrefix d n) ω x i k))
      (fderiv ℝ (fun x => gaussianZeroShellField d a psi ω x i k)) atTop := by
  let p := profileMixedDerivative psi
  have hcp : HasCompactSupport p :=
    hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := contDiff_profileMixedDerivative hpsi.smooth
  have h1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have he : (fun x => gaussianZeroShellField d a psi ω x i k) =
      gaussianSheetSmooth p (gaussianSkewSheetPath a i k ω) :=
    funext fun x => gaussianZeroShellField_apply_of_good hpsi a hω x i k
  rw [he, fderiv_gaussianSheetSmooth_eq hcp h1 (locallyIntegrable_gaussianSkewSheetPath hω a i k)]
  have ht := tendstoLocallyUniformly_gaussianSkewSheet (hcp.fderiv ℝ)
    (h1.continuous_fderiv one_ne_zero) hω a i k
  refine ht.congr fun n x => ?_
  rw [gaussianShellPartial_eq_sheetSmooth hpsi a _ ω i k,
    fderiv_gaussianSheetSmooth_eq hcp h1 (locallyIntegrable_gaussianSkewSheetPartial a i k _ ω)]

private theorem secondFDeriv_gaussianSheetSmooth_eq
    {p : Vec d → ℝ} {F : Vec d → ℝ} (hcp : HasCompactSupport p) (hp : ContDiff ℝ 2 p)
    (hF : LocallyIntegrable F volume) :
    fderiv ℝ (fderiv ℝ (gaussianSheetSmooth p F)) =
      gaussianSheetSmooth (fderiv ℝ (fderiv ℝ p)) F := by
  have h1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  exact (congrArg (fderiv ℝ) (fderiv_gaussianSheetSmooth_eq hcp h1 hF)).trans
    (fderiv_gaussianSheetSmooth_eq (hcp.fderiv ℝ) h2 hF)

private theorem secondFDeriv_gaussianShellPartial_eq (hpsi : IsShellProfile d psi) (a : ℝ)
    (s : Finset (gaussianBasisIndex d)) (ω : GaussianNoiseIndex d → ℝ) (i k : Fin d) :
    fderiv ℝ (fderiv ℝ (fun x => gaussianShellPartial hpsi a s ω x i k)) =
      gaussianSheetSmooth (fderiv ℝ (fderiv ℝ (profileMixedDerivative psi)))
        (gaussianSkewSheetPartial a i k s ω) := by
  have hc := hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hp : ContDiff ℝ 2 (profileMixedDerivative psi) :=
    (contDiff_profileMixedDerivative hpsi.smooth).of_le (by norm_num)
  rw [gaussianShellPartial_eq_sheetSmooth hpsi a s ω i k]
  exact secondFDeriv_gaussianSheetSmooth_eq hc hp (locallyIntegrable_gaussianSkewSheetPartial a i k s ω)

private theorem secondFDeriv_gaussianZeroShellField_eq (hpsi : IsShellProfile d psi) (a : ℝ)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d) (i k : Fin d) :
    fderiv ℝ (fderiv ℝ (fun x => gaussianZeroShellField d a psi ω x i k)) =
      gaussianSheetSmooth (fderiv ℝ (fderiv ℝ (profileMixedDerivative psi)))
        (gaussianSkewSheetPath a i k ω) := by
  have hc := hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hp : ContDiff ℝ 2 (profileMixedDerivative psi) :=
    (contDiff_profileMixedDerivative hpsi.smooth).of_le (by norm_num)
  have he : (fun x => gaussianZeroShellField d a psi ω x i k) =
        gaussianSheetSmooth (profileMixedDerivative psi) (gaussianSkewSheetPath a i k ω) :=
    funext fun x => gaussianZeroShellField_apply_of_good hpsi a hω x i k
  exact (congrArg (fun f : Vec d → ℝ => fderiv ℝ (fderiv ℝ f)) he).trans
    (secondFDeriv_gaussianSheetSmooth_eq hc hp (locallyIntegrable_gaussianSkewSheetPath hω a i k))

noncomputable local instance gaussianScalarSecond_normedAddCommGroup (d : ℕ) :
    NormedAddCommGroup (Vec d →L[ℝ] Vec d →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The second derivatives of each scalar entry converge locally uniformly on the good set. -/
theorem tendstoLocallyUniformly_gaussianShellPartial_secondFDeriv
    (hpsi : IsShellProfile d psi) (a : ℝ) {ω : GaussianNoiseIndex d → ℝ}
    (hω : ω ∈ gaussianSheetGood d) (i k : Fin d) :
    TendstoLocallyUniformly (fun n => fderiv ℝ (fderiv ℝ (fun x =>
      gaussianShellPartial hpsi a (gaussianSheetSubsequencePrefix d n) ω x i k)))
      (fderiv ℝ (fderiv ℝ (fun x => gaussianZeroShellField d a psi ω x i k))) atTop := by
  let p := profileMixedDerivative psi
  have hcp : HasCompactSupport p :=
    hasCompactSupport_profileMixedDerivative (hasCompactSupport_shellProfile hpsi)
  have hp : ContDiff ℝ 2 p :=
    (contDiff_profileMixedDerivative hpsi.smooth).of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ p) := hp.fderiv_right (by norm_num)
  have ht := tendstoLocallyUniformly_gaussianSkewSheet ((hcp.fderiv ℝ).fderiv ℝ)
    (h2.continuous_fderiv one_ne_zero) hω a i k
  have hX := funext (fun n : ℕ => secondFDeriv_gaussianShellPartial_eq hpsi a
    (gaussianSheetSubsequencePrefix d n) ω i k)
  have hY := secondFDeriv_gaussianZeroShellField_eq hpsi a hω i k
  exact hX.symm ▸ hY.symm ▸ ht

/-- Identification of the stored first derivative with the first spatial derivative test. -/
theorem gaussianZeroShellField_deriv_ae (hpsi : IsShellProfile d psi) (a : ℝ)
    (x v : Vec d) (i k : Fin d) :
    (fun ω => (gaussianZeroShellField d a psi ω).deriv x v i k) =ᵐ[noiseLaw (GaussianNoiseIndex d)]
      fun ω => a * matrixNoiseValue i k (gaussianProfileFirstTest hpsi x v) ω := by
  apply gaussianMatrixPartialTest_limit_ae
  intro ω hω
  have ht := TendstoLocallyUniformly.tendstoLocallyUniformlyOn (s := Set.univ)
    (tendstoLocallyUniformly_gaussianShellPartial_fderiv hpsi a hω i k)
  have hx := ht.tendsto_at (Set.mem_univ x)
  have hl := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hx
  have hf := (contDiff_profileTranslateLp hpsi).differentiable (by norm_num)
  have hEq (n : ℕ) :
      fderiv ℝ (fun y => gaussianShellPartial hpsi a
        (gaussianSheetSubsequencePrefix d n) ω y i k) x v =
      gaussianMatrixPartialTest a i k (gaussianSheetSubsequencePrefix d n) ω
        (gaussianProfileFirstTest hpsi x v) := by
    let L := gaussianMatrixPartialTest a i k (gaussianSheetSubsequencePrefix d n) ω
    have hfn := gaussianShellPartial_eq_matrixPartialTest hpsi a
      (gaussianSheetSubsequencePrefix d n) ω i k
    exact (congrArg (fun f : Vec d → ℝ => fderiv ℝ f x v) hfn).trans
      (congrArg (fun f : Vec d → Vec d →L[ℝ] ℝ => f x v) (field_fderiv_comp L hf))
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, gaussianEntry_fderiv] using
    (Tendsto.congr hEq hl)

/-- Identification of the stored second derivative with the second spatial derivative test. -/
theorem gaussianZeroShellField_secondDeriv_ae (hpsi : IsShellProfile d psi) (a : ℝ)
    (x v u : Vec d) (i k : Fin d) :
    (fun ω => (gaussianZeroShellField d a psi ω).secondDeriv x v u i k) =ᵐ[
        noiseLaw (GaussianNoiseIndex d)]
      fun ω => a * matrixNoiseValue i k (gaussianProfileSecondTest hpsi x v u) ω := by
  apply gaussianMatrixPartialTest_limit_ae
  intro ω hω
  have ht := TendstoLocallyUniformly.tendstoLocallyUniformlyOn (s := Set.univ)
    (tendstoLocallyUniformly_gaussianShellPartial_secondFDeriv hpsi a hω i k)
  have hx := ht.tendsto_at (Set.mem_univ x)
  have hcont : Continuous (fun D : Vec d →L[ℝ] Vec d →L[ℝ] ℝ => D v u) :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ) v).continuous
  have hl := (hcont.tendsto _).comp hx
  have hf := (contDiff_profileTranslateLp hpsi).differentiable (by norm_num)
  have h1 : ContDiff ℝ 2 (profileTranslateLp hpsi) :=
    (contDiff_profileTranslateLp hpsi).of_le (by norm_num)
  have hdf := (h1.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hEq (n : ℕ) :
      fderiv ℝ (fderiv ℝ (fun y => gaussianShellPartial hpsi a
        (gaussianSheetSubsequencePrefix d n) ω y i k)) x v u =
      gaussianMatrixPartialTest a i k (gaussianSheetSubsequencePrefix d n) ω
        (gaussianProfileSecondTest hpsi x v u) := by
    let L := gaussianMatrixPartialTest a i k (gaussianSheetSubsequencePrefix d n) ω
    have hfn := gaussianShellPartial_eq_matrixPartialTest hpsi a
      (gaussianSheetSubsequencePrefix d n) ω i k
    exact (congrArg (fun f : Vec d → ℝ => fderiv ℝ (fderiv ℝ f) x v u) hfn).trans
      (field_secondFDeriv_comp L hf hdf x v u)
  simpa only [Function.comp_def, gaussianEntry_secondFDeriv] using (Tendsto.congr hEq hl)

end SpontaneousStochasticity.Gaussian
