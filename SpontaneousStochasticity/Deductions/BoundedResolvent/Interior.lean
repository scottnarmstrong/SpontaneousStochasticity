module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Brown.Forcing
import SpontaneousStochasticity.Strongrate.ResolventLoad
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Viscous.Data.Freezing
import SpontaneousStochasticity.Viscous.Data.Series

/-! # The Newtonian load and the cutoff interior estimate -/

public section

namespace SpontaneousStochasticity.Deductions.BoundedResolvent

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Filter Set TopologicalSpace
open Homogenization.Book.Ch02 CurrentResults Yaglom Holdercut Viscous
open scoped ENNReal Distributions

variable {d : ℕ}

/-- The interior portion of the cutoff regularity estimate, with the original
half-Hölder divergence load and the literal depth. -/
@[expose] def InteriorEstimate (K : Vec d → Mat d) (y : Vec d) (m : ℤ) (ν α C : ℝ)
    (X : ℕ) (s : ℝ) : Prop :=
  let Q := openCube y ((3 : ℝ) ^ m)
  let V := openCube y ((3 : ℝ) ^ (m - 1))
  ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ⊤ →
    ∀ w : H1Function Q,
      IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + K x) Q w g →
      ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ Q)] w.toFun ∧
        ContinuousOn v V ∧ ∀ x ∈ V, ∀ z ∈ V,
          (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
            C * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
              holdercutEstimateDatum m y s w.toFun g * euclideanDist x z ^ α

private theorem newton_seminorm {Q : Set (Vec d)} {g : Vec d → Vec d} {A : ℝ}
    (_hA : 0 ≤ A) (hH : ∀ x ∈ Q, ∀ y ∈ Q, vecNorm (g x - g y) ≤ A * Real.sqrt (vecNorm (x - y))) :
    holdercutDataSeminorm Q g ≤ ENNReal.ofReal A := by
  simp only [holdercutDataSeminorm, iSup_le_iff]
  intro x hx y hy hxy
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < euclideanDist x y := by
    rw [euclideanDist_eq_norm_sub_ofVec]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hxy
      ((HilbertVec.continuousLinearEquivVec d).symm.injective h)))
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr
  have h := hH x hx y hy
  rwa [viscous_vecNorm_eq_euclideanNorm, viscous_vecNorm_eq_euclideanNorm, Real.sqrt_eq_rpow] at h

/-- Restrict the unit weak equation to an interior cube and express the scalar
residual as a divergence, with the half-Hölder bound from the Newtonian field. -/
theorem unit_newton_load (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (k : OmegaReg d γ) (y : Vec d) (m : ℤ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (G : Opens (Vec d))
      (hQG : openCube y ((3 : ℝ) ^ m) ⊆ (G : Set (Vec d)))
      (f : ScalarL2 (G : Set (Vec d))) (ν : PosReal) (w : H1Function (G : Set (Vec d))),
      UnitSolution (anchoredStream hg k) G f ν w →
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |f x| ≤ D) →
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |w.toFun x| ≤ D) →
      let Q := openCube y ((3 : ℝ) ^ m)
      let wQ := w.restrict (Resolvent.killed_openCube_domain y ((3 : ℝ) ^ m)).isOpen hQG
      ∃ g : Vec d → Vec d,
        IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + anchoredStream hg k x) Q wQ g ∧
        holdercutDataSeminorm Q g ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, hnewt⟩ := Brown.brownian_newton_divergence d hd
  let r := (3 : ℝ) ^ m
  let R := (3 : ℝ) ^ ((m : ℝ) / 2)
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨C * r * (2 * D) / R, by positivity, ?_⟩
  intro G hQG f ν w hw hf hub Q wQ
  let b : Vec d → ℝ := fun x => f x - w.toFun x
  have hb : ∀ᵐ x ∂volume.restrict Q, ‖b x‖ ≤ 2 * D := by
    filter_upwards [ae_mono (Measure.restrict_mono hQG le_rfl) hf,
      ae_mono (Measure.restrict_mono hQG le_rfl) hub] with x hx hy
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith only [hx, hy])
  have hbL2 : MemLp b 2 (volume.restrict Q) :=
    ((Lp.memLp f).sub w.memL2).mono_measure (Measure.restrict_mono hQG le_rfl)
  have hbTop := memLp_top_of_bound hbL2.aestronglyMeasurable (2 * D) hb
  have hbn : lpNorm b ∞ (volume.restrict Q) ≤ 2 * D := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hbTop.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨g, A, hA, hAB, hH, hdiv⟩ := hnewt y m b hbTop
  have hA' : A ≤ C * r * (2 * D) / R := by
    apply (le_div_iff₀ hR).mpr
    rw [mul_comm A R]
    exact hAB.trans (mul_le_mul_of_nonneg_left hbn (by positivity))
  refine ⟨g, ?_, (newton_seminorm hA hH).trans (ENNReal.ofReal_le_ofReal hA')⟩
  let a := fun x => ν.1 • (1 : Mat d) + anchoredStream hg k x
  let F := fun x => matVecMul (a x) (wQ.grad x)
  have hQ := Resolvent.killed_openCube_domain y r
  obtain ⟨_, hell⟩ := Resolvent.killed_exists_viscous_ellipticity hQ ν.2
    (anchoredStream_skew hg k) (anchoredStream_continuous hg k).continuousOn
  have hflux : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict Q) :=
    memLp_pi_iff.1 (memVectorL2_matVecMul_of_isEllipticFieldOn hell wQ.grad_memVectorL2)
  have hweak := Resolvent.killed_flux_weak_of_smooth hflux hbL2 (by
    intro φ hφ hc hs
    let ψ : 𝓓(G, ℝ) := ⟨φ, hφ, hc, hs.trans hQG⟩
    have he := hw.2 ψ
    have hl : (∫ x in (G : Set (Vec d)), (w.toScalarL2 x - f x) * ψ x) =
        -(∫ x in Q, b x * φ x) := by
      rw [← integral_neg]
      have hz : (∫ x in (G : Set (Vec d)), (w.toScalarL2 x - f x) * ψ x) =
          ∫ x in Q, (w.toScalarL2 x - f x) * ψ x := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := (G : Set (Vec d)))
          (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (ψ.tsupport_subset h)), mul_zero]),
          setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q)
          (fun x hx => by rw [show ψ x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero])]
      rw [hz]
      apply integral_congr_ae
      filter_upwards [ae_mono (Measure.restrict_mono hQG le_rfl) w.coeFn_toScalarL2] with x hx
      change (w.toScalarL2 x - f x) * φ x = -(b x * φ x)
      rw [hx]; dsimp [b]; ring
    have hr : (∫ x in (G : Set (Vec d)), vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x)
        (w.grad x)) (fun i => fderiv ℝ (⇑ψ) x (basisVec i))) =
        ∫ x in Q, vecDot (F x) (euclideanGradient φ x) := by
      change (∫ x in (G : Set (Vec d)), vecDot (F x) (euclideanGradient φ x)) = _
      have hz (x : Vec d) (hx : x ∉ Q) : vecDot (F x) (euclideanGradient φ x) = 0 := by
        have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hs h))
        simp [euclideanGradient, euclideanCoordDeriv, hd, vecDot]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (fun h => hx (hQG h))),
        setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    rw [hl, hr] at he
    exact (neg_injective he).symm)
  intro φ
  rw [hdiv φ, neg_neg]
  exact hweak φ

/-- The unit solution has a uniform local Hölder estimate when the depths and
inverse effective diffusivities stay bounded. -/
theorem uniform_interior_holder (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (k : OmegaReg d γ) (y : Vec d) (m : ℤ) (D C α s₀ : ℝ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hα : α ≤ 1) (hs₀ : 0 < s₀) (N : ℕ) :
    ∃ H ≥ (0 : ℝ), ∀ (G : Opens (Vec d))
      (_hQG : openCube y ((3 : ℝ) ^ m) ⊆ (G : Set (Vec d)))
      (f : ScalarL2 (G : Set (Vec d))) (ν : PosReal) (w : H1Function (G : Set (Vec d)))
      (X : ℕ) (s : ℝ), X ≤ N → s₀ ≤ s →
      InteriorEstimate (anchoredStream hg k) y m ν.1 α C X s →
      UnitSolution (anchoredStream hg k) G f ν w →
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |f x| ≤ D) →
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |w.toFun x| ≤ D) →
      let V := openCube y ((3 : ℝ) ^ (m - 1))
      ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] ⇑w.toScalarL2 ∧
        ContinuousOn v V ∧ ∀ x ∈ V, ∀ z ∈ V, |v x - v z| ≤ H * euclideanDist x z ^ α := by
  obtain ⟨B, hB, hnewt⟩ := unit_newton_load hd hg k y m D hD
  let Q := openCube y ((3 : ℝ) ^ m)
  let V := openCube y ((3 : ℝ) ^ (m - 1))
  let A := D + s₀⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * B
  let H := C * (3 : ℝ) ^ ((1 - α) * (N : ℝ) / 2) * A / (3 : ℝ) ^ (α * (m : ℝ))
  refine ⟨H, by dsimp [H, A]; positivity, ?_⟩
  intro G hQG f ν w X s hX hs hreg hw hf hub V'
  have hspos := hs₀.trans_le hs
  have hQ := Resolvent.killed_openCube_domain y ((3 : ℝ) ^ m)
  let wQ := w.restrict hQ.isOpen hQG
  obtain ⟨g, hweak, hsem⟩ := hnewt G hQG f ν w hw hf hub
  have hvol : volume Q = ENNReal.ofReal (((3 : ℝ) ^ m) ^ d) :=
    Classical.volume_openCube_side y (by positivity)
  have hosc := Strongrate.strongrate_oscillation_le hQ.isOpen.measurableSet
    (hvol ▸ ENNReal.ofReal_pos.mpr (by positivity : 0 < ((3 : ℝ) ^ m) ^ d))
    (hvol.trans_ne ENNReal.ofReal_ne_top) wQ.memL2 hD
      (ae_mono (Measure.restrict_mono hQG le_rfl) hub)
  have hdata : holdercutEstimateDatum m y s wQ.toFun g ≤ A := by
    unfold holdercutEstimateDatum A
    refine add_le_add hosc ?_
    have hb := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsem).trans_eq (ENNReal.toReal_ofReal hB)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (inv_anti₀ hs₀ hs) (by positivity)) hb
      ENNReal.toReal_nonneg (by positivity)
  obtain ⟨v, hvae, hvc, hVH⟩ := hreg g (hsem.trans_lt ENNReal.ofReal_lt_top) wQ hweak
  have hVQ : V ⊆ Q := by
    dsimp [V, Q]
    rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
    apply Metric.ball_subset_ball
    exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
  rw [inter_eq_left.mpr hVQ] at hvae
  refine ⟨v, hvae.trans (ae_mono (Measure.restrict_mono (hVQ.trans hQG) le_rfl) w.coeFn_toScalarL2.symm), hvc, ?_⟩
  intro x hx z hz
  have h := hVH x hx z hz
  have hpower : (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) ≤ (3 : ℝ) ^ ((1 - α) * (N : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    gcongr
  have h' : (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
      C * (3 : ℝ) ^ ((1 - α) * (N : ℝ) / 2) * A * euclideanDist x z ^ α :=
    h.trans (by
      have hd0 : 0 ≤ holdercutEstimateDatum m y s wQ.toFun g :=
        add_nonneg (normalizedL2On_nonneg _ _) (by positivity)
      have he0 : 0 ≤ euclideanDist x z ^ α := Real.rpow_nonneg (euclideanDist_nonneg _ _) _
      gcongr)
  dsimp only [H]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (3 : ℝ) ^ (α * (m : ℝ)))).mpr
  rwa [mul_comm |v x - v z|]

end SpontaneousStochasticity.Deductions.BoundedResolvent
