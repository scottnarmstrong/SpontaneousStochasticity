module

public import Homogenization.Sobolev.H1.Definitions
public import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Trace.Density
import Homogenization.Sobolev.Foundations.Cutoff.OpenSet
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.Localizations

/-! # Smooth Sobolev approximations supported inside the test domain -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization MeasureTheory TopologicalSpace Set Filter
open scoped Distributions ENNReal Topology

variable {d : ℕ}

private theorem tendsto_restrict_eLpNorm_zero {K Q : Set (Vec d)} (hKQ : K ⊆ Q)
    {f : ℕ → Vec d → ℝ}
    (hf : Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict Q)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 (volume.restrict K)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ => bot_le)
    (fun n => eLpNorm_mono_measure (f n) (Measure.restrict_mono hKQ le_rfl))

private theorem tendsto_mul_eLpNorm_zero {μ : Measure (Vec d)} {f : ℕ → Vec d → ℝ}
    {η : Vec d → ℝ} (hη : MemLp η ∞ μ)
    (ht : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => η x * f n x) 2 μ) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => eLpNorm η ∞ μ * eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul ht (.inr hη.eLpNorm_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => bot_le) (fun n =>
      eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (f := f n) 2 hη.aestronglyMeasurable)

/-- A compactly supported Sobolev test on an open domain admits smooth
approximants supported in one compact subset of that domain. On this set,
values and every weak partial derivative converge in (L^2). The original
weak gradient vanishes almost everywhere on the remaining part of the domain. -/
theorem exists_energyform_supported_test_approx (G : Opens (Vec d))
    (v : H1Function (G : Set (Vec d))) (hv : HasCompactSupport (⇑v))
    (hvG : tsupport (⇑v) ⊆ (G : Set (Vec d))) :
    ∃ (K : Set (Vec d)) (φ : ℕ → 𝓓(G, ℝ)), IsCompact K ∧ K ⊆ (G : Set (Vec d)) ∧
      tsupport (⇑v) ⊆ K ∧ (∀ n, tsupport (⇑(φ n)) ⊆ K) ∧
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), x ∉ K → v.grad x = 0) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - v x) 2 (volume.restrict K))
        atTop (𝓝 0) ∧
      ∀ i : Fin d, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (⇑(φ n)) x (basisVec i) - v.grad x i) 2
        (volume.restrict K)) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hR⟩ := hv.isBounded.subset_ball (0 : Vec d)
  let r := 2 * max 1 R
  have hr : 0 < r := mul_pos two_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let Q := openCube (0 : Vec d) r
  have hQ : IsOpen Q := (Trace.trace_openCube_domain 0 r).isOpen
  have hvQ : tsupport (⇑v) ⊆ Q := by
    change _ ⊆ openCube (0 : Vec d) r
    rw [Classical.openCube_eq_supBall 0 hr, show r / 2 = max 1 R by dsimp [r]; ring]
    exact hR.trans (Metric.ball_subset_ball (le_max_right _ _))
  obtain ⟨η, hη, _, hη1, hηGQ⟩ :=
    exists_contDiff_one_on_compact_tsupport_subset hv
      (subset_inter hvG hvQ) (G.isOpen.inter hQ)
  let K := tsupport η
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport η)
      ((Trace.trace_openCube_domain 0 r).isBoundedDomain.isBounded.subset
        (hηGQ.trans inter_subset_right))
  have hKG : K ⊆ (G : Set (Vec d)) := hηGQ.trans inter_subset_left
  have hKQ : K ⊆ Q := hηGQ.trans inter_subset_right
  have hvK : tsupport (⇑v) ⊆ K := fun x hx =>
    subset_tsupport η (by rw [Function.mem_support, hη1 hx]; exact one_ne_zero)
  have heta_mul (x : Vec d) : η x * v x = v x := by
    by_cases hx : x ∈ tsupport (⇑v)
    · rw [show η x = 1 from hη1 hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  let w : H1Function Q := WeakPoissonEquationOn.localizedMulContDiffHasCompactSupportToAmbient
    (U := Set.univ) v G.isOpen.measurableSet (subset_univ (G : Set (Vec d))) hη hK hKG |>.restrict hQ
      (subset_univ Q)
  have hw (x : Vec d) : w x = v x := heta_mul x
  let z : H1Function (G : Set (Vec d)) :=
    WeakPoissonEquationOn.localizedMulContDiffHasCompactSupportToAmbient
      (U := Set.univ) w hQ.measurableSet (subset_univ Q) hη hK hKQ |>.restrict G.isOpen (subset_univ _)
  have hz (x : Vec d) : z x = v x := by
    change η x * w x = v x
    rw [hw, heta_mul]
  have hgrad : z.grad =ᵐ[volume.restrict (G : Set (Vec d))] v.grad :=
    Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq G.isOpen (Eventually.of_forall hz)
  have hzgrad (x : Vec d) (i : Fin d) : z.grad x i =
      η x * w.grad x i + w x * fderiv ℝ η x (basisVec i) := rfl
  obtain ⟨F, hF, hF0, hF1⟩ := Trace.exists_trace_openCube_smooth_approx hr w
  have hsupp (n : ℕ) : tsupport (fun x => η x * F n x) ⊆ K := by
    apply closure_mono
    exact Function.support_mul_subset_left _ _
  let φ (n : ℕ) : 𝓓(G, ℝ) :=
    ⟨fun x => η x * F n x, hη.mul (hF n),
      hK.of_isClosed_subset (isClosed_tsupport _) (hsupp n), (hsupp n).trans hKG⟩
  have hz0 : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), x ∉ K → v.grad x = 0 := by
    filter_upwards [hgrad] with x hx hxK
    rw [← hx]
    funext i
    rw [hzgrad, image_eq_zero_of_notMem_tsupport hxK,
      fderiv_of_notMem_tsupport (𝕜 := ℝ) hxK, zero_apply,
      mul_zero, zero_mul, add_zero, Pi.zero_apply]
  have hηLp : MemLp η ∞ (volume.restrict K) :=
    hη.continuous.memLp_top_of_hasCompactSupport hK _
  refine ⟨K, φ, hK, hKG, hvK, hsupp, hz0, ?_, ?_⟩
  · have h0 := tendsto_mul_eLpNorm_zero hηLp (tendsto_restrict_eLpNorm_zero hKQ hF0)
    refine (tendsto_congr fun n => ?_).mp h0
    congr 1
    funext x
    change η x * (F n x - w x) = η x * F n x - v x
    rw [mul_sub, hw, heta_mul]
  · intro i
    let D (x : Vec d) := fderiv ℝ η x (basisVec i)
    let DF (n : ℕ) (x : Vec d) := fderiv ℝ (F n) x (basisVec i)
    have hD : MemLp D ∞ (volume.restrict K) :=
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
        ((show HasCompactSupport η from hK).fderiv_apply (𝕜 := ℝ) (basisVec i)) _
    have ht₁ := tendsto_mul_eLpNorm_zero hηLp
      (tendsto_restrict_eLpNorm_zero hKQ (hF1 i))
    have ht₂ := tendsto_mul_eLpNorm_zero hD
      (tendsto_restrict_eLpNorm_zero hKQ hF0)
    have ht := ht₁.add ht₂
    rw [add_zero] at ht
    have hEqG := ae_mono (Measure.restrict_mono hKG le_rfl) hgrad
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
    intro n
    have heq : (fun x => fderiv ℝ (⇑(φ n)) x (basisVec i) - v.grad x i)
        =ᵐ[volume.restrict K] (fun x => η x * (DF n x - w.grad x i) +
          D x * (F n x - w x)) := by
      filter_upwards [hEqG] with x hx
      rw [← hx, hzgrad]
      change fderiv ℝ (fun y => η y * F n y) x (basisVec i) - _ = _
      rw [fderiv_fun_mul (hη.differentiable (by simp) _)
        ((hF n).differentiable (by simp) _)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      dsimp only [D, DF]
      ring
    dsimp only
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_add_le (by norm_num)

end SpontaneousStochasticity.Energyform
