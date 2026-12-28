module

public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Shell.Actions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Dilation of real stationary potential fields

Changing variables in a smooth gradient generator sends it to a scalar
multiple of another generator. The measure-preserving dilation therefore
preserves the closed potential space and its orthogonal complement.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Algsuperdiff.Frozen.Assumptions Homogenization Grad
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private noncomputable def potentialPullback (hP : ShellLaw d gamma cstar P) (k : ℤ) :
    Lp (HilbertVec d) 2 P.toMeasure →ₗᵢ[ℝ] Lp (HilbertVec d) 2 P.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ (Shell.dilate gamma k) (Shell.measurePreserving_dilate hP k)

private theorem ae_potentialPullback (hP : ShellLaw d gamma cstar P) (k : ℤ)
    (f : Lp (HilbertVec d) 2 P.toMeasure) :
    (potentialPullback hP k f : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      f ∘ Shell.dilate gamma k :=
  Lp.coeFn_compMeasurePreserving f (Shell.measurePreserving_dilate hP k)

private theorem potentialPullback_inv (hP : ShellLaw d gamma cstar P) (k : ℤ)
    (f : Lp (HilbertVec d) 2 P.toMeasure) :
    potentialPullback hP k (potentialPullback hP (-k) f) = f := by
  apply Lp.ext
  filter_upwards [ae_potentialPullback hP k (potentialPullback hP (-k) f),
    (Shell.measurePreserving_dilate hP k).quasiMeasurePreserving.ae_eq_comp
      (ae_potentialPullback hP (-k) f)] with ω h₁ h₂
  rw [h₁]
  simp only [Function.comp_apply] at h₂ ⊢
  rw [h₂, Shell.dilate_dilate, neg_add_cancel, Shell.dilate_zero]

/-- Pullback by the shell dilation on the real Euclidean-vector L² space. -/
noncomputable def shellPotentialDilation (hP : ShellLaw d gamma cstar P) (k : ℤ) :
    Lp (HilbertVec d) 2 P.toMeasure ≃ₗᵢ[ℝ] Lp (HilbertVec d) 2 P.toMeasure :=
  LinearIsometryEquiv.ofSurjective (potentialPullback hP k) fun f =>
    ⟨potentialPullback hP (-k) f, potentialPullback_inv hP k f⟩

/-- On representatives, real vector pullback is composition with the shell dilation. -/
theorem ae_shellPotentialDilation (hP : ShellLaw d gamma cstar P) (k : ℤ)
    (f : Lp (HilbertVec d) 2 P.toMeasure) :
    (shellPotentialDilation hP k f : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      f ∘ Shell.dilate gamma k :=
  ae_potentialPullback hP k f

private theorem dilate_shellSmoothedGradient (k : ℤ)
    (g : ShellSequence d → ℝ) (ψ : Vec d → ℝ) (ω : ShellSequence d) :
    let R : ℝ := (3 : ℝ) ^ k
    shellSmoothedGradient g ψ (Shell.dilate gamma k ω) =
      (R * (R ^ Module.finrank ℝ (Vec d))⁻¹) •
        shellSmoothedGradient (g ∘ Shell.dilate gamma k) (fun x => ψ (R⁻¹ • x)) ω := by
  let R : ℝ := (3 : ℝ) ^ k
  let φ : Vec d → ℝ := fun x => ψ (R⁻¹ • x)
  let g' := g ∘ Shell.dilate gamma k
  have hR : 0 < R := zpow_pos (by norm_num) _
  have hK (y : Vec d) : shellKernelGradient ψ y = R • shellKernelGradient φ (R • y) := by
    apply HilbertVec.ext
    intro i
    change fderiv ℝ ψ y (basisVec i) = R * fderiv ℝ φ (R • y) (basisVec i)
    simp only [φ, fderiv_comp_smul, smul_smul, inv_mul_cancel₀ hR.ne', one_smul,
      _root_.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  let F (x : Vec d) := shellRealization g' ω x • shellKernelGradient φ x
  change -(∫ y, shellRealization g (Shell.dilate gamma k ω) y • shellKernelGradient ψ y) =
    (R * (R ^ Module.finrank ℝ (Vec d))⁻¹) • -(∫ x, F x)
  have he (y : Vec d) : shellRealization g (Shell.dilate gamma k ω) y • shellKernelGradient ψ y =
      R • F (R • y) := by
    change g (ShellField.translateSequence y (Shell.dilate gamma k ω)) • shellKernelGradient ψ y =
      R • (g (Shell.dilate gamma k (ShellField.translateSequence (R • y) ω)) •
        shellKernelGradient φ (R • y))
    rw [Shell.dilate_translate, hK, smul_comm (g _) R]
  simp_rw [he]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume F R (hR := hR.le),
    smul_smul, smul_neg]

private theorem potentialPullback_mem_shellPotentialSpace (hP : ShellLaw d gamma cstar P)
    (k : ℤ) {f : Lp (HilbertVec d) 2 P.toMeasure}
    (hf : f ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    potentialPullback hP k f ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ := by
  let m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨MeasurableSpace.pi, le_rfl⟩
  let V := (shellPotentialSpace P m).toSubmodule
  let S := Submodule.span ℝ (shellPotentialGenerators P m)
  let T := (potentialPullback hP k).toContinuousLinearMap
  have hspan : S.map T.toLinearMap ≤ V := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.2
    rintro u ⟨g, ψ, B, hg, hB, hψ, hψc, hu⟩
    let R : ℝ := (3 : ℝ) ^ k
    have hR : 0 < R := zpow_pos (by norm_num) _
    let φ : Vec d → ℝ := fun x => ψ (R⁻¹ • x)
    let g' := g ∘ Shell.dilate gamma k
    have hg' : Measurable g' := hg.comp (Shell.measurable_dilate gamma k)
    have hB' (ω : ShellSequence d) : ‖g' ω‖ ≤ B := hB _
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hψ.comp (contDiff_id.const_smul _)
    have hφc : HasCompactSupport φ :=
      hψc.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
    have hmem := memLp_shellSmoothedGradient (P := P) hg' hB' (hφ.of_le (by simp)) hφc
    let v := hmem.toLp (shellSmoothedGradient g' φ)
    have hv : v ∈ V := mem_shellPotentialSpace_generator hg' hB' hφ hφc
    let C := R * (R ^ Module.finrank ℝ (Vec d))⁻¹
    change potentialPullback hP k u ∈ V
    have huv : potentialPullback hP k u = C • v := by
      apply Lp.ext
      filter_upwards [ae_potentialPullback hP k u,
        (Shell.measurePreserving_dilate hP k).quasiMeasurePreserving.ae_eq_comp hu,
        Lp.coeFn_smul C v, hmem.coeFn_toLp] with ω h₁ h₂ h₃ h₄
      rw [h₁, h₃]
      simp only [Function.comp_apply, Pi.smul_apply] at h₂ ⊢
      rw [h₂, show v ω = _ from h₄]
      exact dilate_shellSmoothedGradient k g ψ ω
    rw [huv]
    exact V.smul_mem C hv
  have hc : S.topologicalClosure.map T.toLinearMap ≤ V :=
    (S.topologicalClosure_map T).trans
      (Submodule.topologicalClosure_minimal _ hspan (shellPotentialSpace P m).isClosed')
  exact hc ⟨f, hf, rfl⟩

/-- The orthogonal projection onto the real stationary potential space
commutes with pullback by the shell dilation. -/
theorem shellPotentialProjection_dilation (hP : ShellLaw d gamma cstar P) (k : ℤ)
    (f : Lp (HilbertVec d) 2 P.toMeasure) :
    (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
        (shellPotentialDilation hP k f) =
      shellPotentialDilation hP k
        ((shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection f) := by
  let V := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let T := shellPotentialDilation hP k
  have he : V.map T.toLinearEquiv.toLinearMap = V := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact potentialPullback_mem_shellPotentialSpace hP k hu
    · intro u hu
      exact ⟨potentialPullback hP (-k) u, potentialPullback_mem_shellPotentialSpace hP (-k) hu,
        potentialPullback_inv hP k u⟩
  exact (by simpa only [he, LinearIsometryEquiv.symm_apply_apply] using
    Submodule.starProjection_map_apply T V (T f))

end SpontaneousStochasticity.Riesz
