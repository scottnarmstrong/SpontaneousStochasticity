module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Oscillation
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Energy.MollifiedGradient
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Mollification and weak differentiation inside a translated cube -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Homogenization MeasureTheory Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Radial Energy
open scoped Convolution

variable {ζ : Vec d → ℝ}

theorem shifted_support (h : IsKernel ζ) (m : ℤ) (x : Vec d) :
    tsupport (fun y => radialMollifier ζ m (x-y)) ⊆ cube x m := by
  let T := Homeomorph.addRight (-x)
  have he : (fun y => radialMollifier ζ m (x-y)) =
      (fun y => radialMollifier ζ m (-y)) ∘ T := by
    funext y
    change _ = radialMollifier ζ m (-(y + -x))
    simp [sub_eq_add_neg]
  rw [he, tsupport_comp_eq_preimage]
  intro y hy
  have hh := (block_mollifier_origin_support m h.1 h.2.1 h.2.2.2.2.1).2.2 hy
  rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right] at hh
  rw [cube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_eq_norm]
  exact hh

theorem smooth_integral (h : IsKernel ζ) (m : ℤ) (g : Vec d → Vec d) (x : Vec d)
    {Q : Set (Vec d)} (hs : cube x m ⊆ Q) :
    smooth ζ m g x = ∫ y in Q, radialMollifier ζ m (x-y) • HilbertVec.ofVec (g y) := by
  have he (V : Set (Vec d)) (hV : cube x m ⊆ V) (y : Vec d) (hy : y ∉ V) :
      radialMollifier ζ m (x-y) • HilbertVec.ofVec (g y) = 0 := by
    have hz : radialMollifier ζ m (x-y) = 0 := by
      by_contra hn
      exact hy (hV (shifted_support h m x (subset_tsupport _ hn)))
    rw [hz, zero_smul]
  unfold smooth
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (he _ Set.Subset.rfl),
    setIntegral_eq_integral_of_forall_compl_eq_zero (he _ hs)]

theorem smooth_convolution (h : IsKernel ζ) (m : ℤ) (g : Vec d → Vec d) (x : Vec d)
    {Q : Set (Vec d)} (hm : MeasurableSet Q) (hs : cube x m ⊆ Q) :
    (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      Q.indicator (HilbertVec.ofVec ∘ g)) x = smooth ζ m g x := by
  rw [smooth_integral h m g x hs, ← integral_indicator hm, ← convolution_flip, convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Q <;> simp [hy]

theorem buffer (z : Vec d) (m : ℤ) {x : Vec d} (hx : x ∈ cube z (m+2)) :
    cube x m ⊆ cube z (m+3) := by
  intro y hy
  rw [cube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball,
    zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)] at hx ⊢
  rw [cube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball] at hy
  norm_num at hx ⊢
  linarith only [dist_triangle y x z, hx, hy, show 0 < (3 : ℝ) ^ m by positivity]

/-- On the buffered cube, the derivative of the convolution equals the
mollification of the weak gradient. -/
theorem derivative_eq (h : IsKernel ζ) (z : Vec d) (m : ℤ)
    (w : H1Function (cube z (m+3))) :
    let Q := cube z (m+3)
    let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator w.toFun
    ∀ x ∈ cube z (m+2), HilbertVec.ofVec (fun i => (fderiv ℝ M x) (basisVec i)) =
      smooth ζ m w.grad x := by
  intro Q M x hx
  let k := radialMollifier ζ m
  have hr : 0 < (3 : ℝ) ^ m := by positivity
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec d => ((3 : ℝ) ^ m)⁻¹ • y) := by fun_prop
    exact contDiff_const.mul (h.1.comp hc)
  have hkc : HasCompactSupport k := (h.2.1.comp_smul (inv_ne_zero hr.ne')).mul_left
  have hQ := (cube_open z (m+3)).measurableSet
  have hsQ := (shifted_support h m x).trans (buffer z m hx)
  rw [smooth_integral h m _ x (buffer z m hx)]
  apply PiLp.ext
  intro i
  have hg := (HilbertVec.ofVecL d).comp_memLp' w.grad_memVectorL2
  have hfin : volume Q < ∞ :=
    (Classical.volume_openCube_side z (by positivity : 0 < (3 : ℝ) ^ (m+3))).trans_lt
      ENNReal.ofReal_lt_top
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hfin.ne
  have hker : MemLp (fun y => k (x - y)) ∞ (volume.restrict Q) :=
    (hk.continuous.comp (continuous_const.sub continuous_id)).memLp_top_of_hasCompactSupport
      (hkc.comp_homeomorph (Homeomorph.subLeft x)) _
  have hmem : MemLp (fun y => k (x - y) • HilbertVec.ofVec (w.grad y)) 2 (volume.restrict Q) :=
    hker.smul hg
  have hi := hmem.integrable (by norm_num)
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  change _ = L (∫ y in Q, k (x - y) • HilbertVec.ofVec (w.grad y))
  rw [← L.integral_comp_comm hi]
  exact block_mollification_fderiv_coord hQ w hk hkc x hsQ i

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
