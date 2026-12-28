module

public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Generators

/-!
# Pullback of the first chaos to white noise

The Gaussian realization pulls both generators into the closed range of the
isonormal map. Inverting the isonormal map on its range gives the coefficient
representation of the whole first chaos.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Probability.Stationary
open Homogenization MeasureTheory

variable {d : ℕ} {a gamma : ℝ} {psi : Vec d → ℝ}

private noncomputable def chaosPullback (hpsi : IsShellProfile d psi) (gamma a : ℝ) :
    ScalarL2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure →ₗᵢ[ℝ]
      ScalarL2 (noiseLaw (GaussianNoiseIndex d)) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (gaussianChaos_measurePreserving hpsi gamma a)

private theorem chaosPullback_eq (hpsi : IsShellProfile d psi)
    {f : ScalarL2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure}
    {F : RegCoeffField d → ℝ} (hf : f =ᵐ[(zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure] F)
    (i k : Fin d) (g : GaussianSpatialL2 d)
    (hF : (F ∘ forgetShell ∘ gaussianZeroShellField d a psi) =ᵐ[noiseLaw (GaussianNoiseIndex d)]
      fun ω => a * matrixNoiseValue i k g ω) :
    chaosPullback hpsi gamma a f =
      isonormalL2 (gaussianNoiseBasis d) (a • matrixNoiseTest i k g) := by
  let mp := gaussianChaos_measurePreserving hpsi gamma a
  have h₁ := Lp.coeFn_compMeasurePreserving f mp
  have h₂ := mp.quasiMeasurePreserving.ae hf
  have h₃ := isonormalValue_ae (gaussianNoiseBasis d) (matrixNoiseTest i k g)
  rw [map_smul]
  apply Lp.ext
  filter_upwards [h₁, h₂, hF, h₃, Lp.coeFn_smul a
    (isonormalL2 (gaussianNoiseBasis d) (matrixNoiseTest i k g))] with ω h1 h2 hF h3 h4
  calc
    _ = (F ∘ forgetShell ∘ gaussianZeroShellField d a psi) ω := h1.trans h2
    _ = a * matrixNoiseValue i k g ω := hF
    _ = _ := by
      change a * isonormalValue (gaussianNoiseBasis d) (matrixNoiseTest i k g) ω = _
      rw [h4]
      exact congrArg (a * ·) h3

private theorem chaosPullback_point (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (x : Vec d) (i k : Fin d) :
    chaosPullback hpsi gamma a (gaussianChaosPoint hpsi gamma a x i k) =
      isonormalL2 (gaussianNoiseBasis d) (a • matrixNoiseTest i k (profileTranslateLp hpsi x)) :=
  chaosPullback_eq hpsi (ae_gaussianChaosPoint hpsi gamma a x i k) i k _
    (gaussianZeroShellField_apply_ae hpsi a x i k)

private theorem chaosPullback_entry (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (i k : Fin d) {h : Vec d → ℝ} (hp : IsProbeR h) :
    chaosPullback hpsi gamma a (gaussianChaosEntry hpsi gamma a i k hp) =
      isonormalL2 (gaussianNoiseBasis d) (a • matrixNoiseTest i k (gaussianProfileProbeTest hpsi h)) :=
  chaosPullback_eq hpsi (ae_gaussianChaosEntry hpsi gamma a i k hp) i k _
    (gaussianZeroShellField_entryTestR_ae hpsi a i k hp)

private theorem chaosPullback_mem_range (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (f : firstChaos hpsi gamma a) :
    chaosPullback hpsi gamma a f.1 ∈ (isonormalL2 (gaussianNoiseBasis d)).toLinearMap.range := by
  let I := isonormalL2 (gaussianNoiseBasis d)
  let A := chaosPullback hpsi gamma a
  have hclosed : IsClosed (⇑A ⁻¹' (I.toLinearMap.range : Set (ScalarL2
      (noiseLaw (GaussianNoiseIndex d))))) :=
    (I.isometry.isClosedEmbedding.isClosed_range).preimage A.continuous
  refine Submodule.topologicalClosure_minimal _
    (t := I.toLinearMap.range.comap A.toLinearMap) (Submodule.span_le.2 ?_) hclosed f.2
  rintro _ (⟨x, i, k, rfl⟩ | ⟨i, k, h, _, hp, rfl⟩)
  · exact ⟨_, (chaosPullback_point hpsi gamma a x i k).symm⟩
  · exact ⟨_, (chaosPullback_entry hpsi gamma a i k hp).symm⟩

private noncomputable def chaosPullbackIntoRange (hpsi : IsShellProfile d psi) (gamma a : ℝ) :
    firstChaos hpsi gamma a →ₗᵢ[ℝ] (isonormalL2 (gaussianNoiseBasis d)).toLinearMap.range where
  toFun f := ⟨chaosPullback hpsi gamma a f.1, chaosPullback_mem_range hpsi gamma a f⟩
  map_add' f g := Subtype.ext (map_add (chaosPullback hpsi gamma a) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (chaosPullback hpsi gamma a) c f.1)
  norm_map' f := (chaosPullback hpsi gamma a).norm_map f.1

/-- White-noise coefficients of a first-chaos random variable. -/
noncomputable def chaosCoefficientIsometry (hpsi : IsShellProfile d psi) (gamma a : ℝ) :
    firstChaos hpsi gamma a →ₗᵢ[ℝ] GaussianNoiseL2 d :=
  (isonormalL2 (gaussianNoiseBasis d)).equivRange.symm.toLinearIsometry.comp
    (chaosPullbackIntoRange hpsi gamma a)

theorem chaosCoefficientIsometry_point (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (x : Vec d) (i k : Fin d) :
    chaosCoefficientIsometry hpsi gamma a
      ⟨gaussianChaosPoint hpsi gamma a x i k, gaussianChaosPoint_mem_firstChaos hpsi gamma a x i k⟩ =
      a • matrixNoiseTest i k (profileTranslateLp hpsi x) := by
  apply (isonormalL2 (gaussianNoiseBasis d)).equivRange.injective
  simp only [chaosCoefficientIsometry, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  exact Subtype.ext (chaosPullback_point hpsi gamma a x i k)

open scoped ContDiff

theorem chaosCoefficientIsometry_entry (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (i k : Fin d) {h : Vec d → ℝ} (hc : ContDiff ℝ ∞ h) (hp : IsProbeR h) :
    chaosCoefficientIsometry hpsi gamma a
      ⟨gaussianChaosEntry hpsi gamma a i k hp, gaussianChaosEntry_mem_firstChaos hpsi gamma a i k hc hp⟩ =
      a • matrixNoiseTest i k (gaussianProfileProbeTest hpsi h) := by
  apply (isonormalL2 (gaussianNoiseBasis d)).equivRange.injective
  simp only [chaosCoefficientIsometry, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  exact Subtype.ext (chaosPullback_entry hpsi gamma a i k hp)

end SpontaneousStochasticity.Gaussian
