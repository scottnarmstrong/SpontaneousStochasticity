module

public import SpontaneousStochasticity.Newton.CubeBounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import SpontaneousStochasticity.Newton.Fundamental
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Distributional divergence of the Newtonian field -/

public section

open Homogenization MeasureTheory WithLp Function Set
open scoped ENNReal

namespace SpontaneousStochasticity.Newton

variable {d : ℕ} {z : Vec d} {a : ℝ} {b : Vec d → ℝ}

private theorem kernel_distributional_divergence_vec (hd : 0 < d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (y : Vec d) :
    (∫ x, fderiv ℝ φ x (ofLp (newtonKernel (toLp 2 (x - y))))) = -φ y := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ e
  have hψ : ContDiff ℝ 1 ψ := hφ.comp e.toContinuousLinearMap.contDiff
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph e.toHomeomorph
  have hderiv (x : Vec d) (v : EuclideanSpace ℝ (Fin d)) : fderiv ℝ ψ (toLp 2 x) v = fderiv ℝ φ x (ofLp v) := by
    have h := (hφ.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp (toLp 2 x)
      e.toContinuousLinearMap.hasFDerivAt
    exact congrFun (congrArg DFunLike.coe h.fderiv) v
  have he := PiLp.volume_preserving_toLp (Fin d)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun w => fderiv ℝ ψ w (newtonKernel (w - toLp 2 y))
  calc
    _ = ∫ x : Vec d, (G ∘ toLp 2) x := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hderiv x _).symm)
    _ = ∫ x : EuclideanSpace ℝ (Fin d), G x := he.integral_comp (MeasurableEquiv.toLp 2 (Vec d)).measurableEmbedding G
    _ = _ := newton_kernel_distributional_divergence hd hψ hψc (toLp 2 y)

private theorem pairing_integrable_prod (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    let μ := volume.restrict (openCube z a)
    Integrable (fun p : Vec d × Vec d =>
      b p.1 * fderiv ℝ φ p.2 (ofLp (newtonKernel (toLp 2 (p.2 - p.1))))) (μ.prod μ) := by
  let μ : Measure (Vec d) := volume.restrict (openCube z a)
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let f (y x : Vec d) := b y * fderiv ℝ φ x (e (newtonKernel (toLp 2 (x - y))))
  let : IsFiniteMeasure μ := ⟨by
    simp [μ, Measure.restrict_apply, Classical.volume_openCube_side z ha]⟩
  have hfcont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hev : Continuous (fun p : (Vec d →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) => p.1 (e p.2)) :=
    continuous_fst.clm_apply (e.continuous.comp continuous_snd)
  have hk : Measurable (fun p : Vec d × Vec d => newtonKernel (toLp 2 (p.2 - p.1))) :=
    newton_kernel_measurable.comp <| (MeasurableEquiv.toLp 2 (Vec d)).measurable.comp
      (measurable_snd.sub measurable_fst)
  have hm : AEStronglyMeasurable (uncurry f) (μ.prod μ) :=
    hb.aestronglyMeasurable.comp_fst.mul
      (hev.measurable.comp ((hfcont.measurable.comp measurable_snd).prodMk hk)).aestronglyMeasurable
  change Integrable (uncurry f) (μ.prod μ)
  refine (integrable_prod_iff hm).mpr ?_
  obtain ⟨C, hC⟩ := hfcont.bounded_above_of_compact_support (hc.fderiv ℝ)
  let A := newtonSphereArea d
  let B := lpNorm b ∞ μ
  let L := B * (max 0 C * (‖e.toContinuousLinearMap‖ * A⁻¹))
  let R : ℝ := (d + 1 : ℝ) * a
  have hA := newton_sphereArea_pos hd
  have hL : 0 ≤ L := mul_nonneg lpNorm_nonneg <|
    mul_nonneg (le_max_left _ _) (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hA.le))
  have hsection : ∀ᵐ y ∂μ, Integrable (f y) μ ∧ (∫ x, ‖f y x‖ ∂μ) ≤ L * (A * R) := by
    filter_upwards [ae_restrict_mem (newton_cube_measurable z a), ae_le_lpNorm_exponent_top hb] with y hy hyb
    let g (x : Vec d) := L * ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d)
    obtain ⟨hi, hI⟩ := newton_cube_radial_bound hd ha (s := 0) zero_lt_one (subset_closure hy)
    simp only [sub_zero, Real.rpow_one, div_one] at hi hI
    have hg : Integrable g μ := hi.const_mul L
    have hfg : ∀ᵐ x ∂μ, ‖f y x‖ ≤ g x := Filter.Eventually.of_forall fun x => by
      have hnorm : ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ = ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ :=
        norm_sub_rev (toLp 2 x : EuclideanSpace ℝ (Fin d)) (toLp 2 y)
      have hdφ : ‖fderiv ℝ φ x‖ ≤ max 0 C := (hC x).trans (le_max_right _ _)
      have hmφ : ‖fderiv ℝ φ x (e (newtonKernel (toLp 2 (x - y))))‖ ≤
          max 0 C * (‖e.toContinuousLinearMap‖ *
            (A⁻¹ * ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d))) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hdφ ?_ (norm_nonneg _) (le_max_left _ _))
        refine (ContinuousLinearMap.le_opNorm e.toContinuousLinearMap _).trans ?_
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [← hnorm]
        exact newton_kernel_norm_le hd _
      change ‖b y * fderiv ℝ φ x (e (newtonKernel (toLp 2 (x - y))))‖ ≤ g x
      rw [norm_mul]
      exact (mul_le_mul hyb hmφ (norm_nonneg _) lpNorm_nonneg).trans_eq (by dsimp [g, L]; ring)
    have hsec : Measurable (f y) := by
      have harg : Measurable (fun x : Vec d => newtonKernel (toLp 2 (x - y))) :=
        newton_kernel_measurable.comp <| (MeasurableEquiv.toLp 2 (Vec d)).measurable.comp
          (measurable_id.sub_const y)
      exact measurable_const.mul (hev.measurable.comp (hfcont.measurable.prodMk harg))
    have hfi : Integrable (f y) μ := hg.mono' hsec.aestronglyMeasurable hfg
    refine ⟨hfi, (integral_mono_ae hfi.norm hg hfg).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI hL
  refine ⟨hsection.mono fun _ hy => hy.1, ?_⟩
  refine (integrable_const (L * (A * R))).mono' hm.norm.integral_prod_right' ?_
  filter_upwards [hsection] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hy.2

/-- Testing against compactly supported smooth functions on the open cube gives
`div (newtonField z a b) = b`. One continuous derivative suffices for the identity. -/
theorem newton_field_weak_divergence (hd : 0 < d) (ha : 0 < a)
    (hb : MemLp b ∞ (volume.restrict (openCube z a))) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hQ : tsupport φ ⊆ openCube z a) :
    (∫ x in openCube z a, fderiv ℝ φ x (ofLp (newtonField z a b x))) =
      -(∫ x in openCube z a, b x * φ x) := by
  let Q := openCube z a
  let μ := volume.restrict Q
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let f (y x : Vec d) := b y * fderiv ℝ φ x (ofLp (newtonKernel (toLp 2 (x - y))))
  have hf : Integrable (uncurry f) (μ.prod μ) := pairing_integrable_prod hd ha hb hφ hc
  have hkernel (y : Vec d) :
      (∫ x, fderiv ℝ φ x (ofLp (newtonKernel (toLp 2 (x - y)))) ∂μ) = -φ y := by
    rw [← kernel_distributional_divergence_vec hd hφ hc y, ← integral_indicator (newton_cube_measurable z a)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Q
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      change 0 = fderiv ℝ φ x _
      rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hQ ht)), zero_apply]
  calc
    _ = ∫ x, ∫ y, f y x ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (newton_cube_measurable z a)] with x hx
      let T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (fderiv ℝ φ x).comp e.toContinuousLinearMap
      change T (∫ y, b y • newtonKernel (toLp 2 (x - y)) ∂μ) = _
      rw [← T.integral_comp_comm (newton_field_integrableOn hd ha hb (subset_closure hx))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
        change T (b y • newtonKernel (toLp 2 (x - y))) = b y * T (newtonKernel (toLp 2 (x - y)))
        rw [map_smul, smul_eq_mul])
    _ = ∫ y, ∫ x, f y x ∂μ ∂μ := (integral_integral_swap hf).symm
    _ = _ := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [f, integral_const_mul, hkernel, mul_neg]

/-- The weak divergence and the essential supremum estimate, with a dimension-only constant. -/
theorem newton_field_divergence_and_size (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (M : ℤ) (b : Vec d → ℝ),
      let a := (3 : ℝ) ^ M
      let Q := openCube z a
      MemLp b ∞ (volume.restrict Q) →
      (∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x in Q, fderiv ℝ φ x (ofLp (newtonField z a b x))) = -(∫ x in Q, b x * φ x)) ∧
      MemLp (newtonField z a b) ∞ (volume.restrict Q) ∧
      lpNorm (newtonField z a b) ∞ (volume.restrict Q) ≤ C * a * lpNorm b ∞ (volume.restrict Q) := by
  refine ⟨d + 1, by positivity, ?_⟩
  intro z M b a Q hb
  have ha : 0 < a := zpow_pos (by norm_num) _
  have hd' : 0 < d := by omega
  have hF : MemLp (newtonField z a b) ∞ (volume.restrict Q) := by
    refine memLp_top_of_bound (newton_field_aestronglyMeasurable hb.aestronglyMeasurable)
      ((d + 1 : ℝ) * a * lpNorm b ∞ (volume.restrict Q)) ?_
    filter_upwards [ae_restrict_mem (newton_cube_measurable z a)] with x hx
    exact newton_field_norm_le hd' ha hb (subset_closure hx)
  exact ⟨fun _ hφ hc hQ => newton_field_weak_divergence hd' ha hb hφ hc hQ,
    hF, newton_field_lpNorm_le hd' ha hb⟩

end SpontaneousStochasticity.Newton
