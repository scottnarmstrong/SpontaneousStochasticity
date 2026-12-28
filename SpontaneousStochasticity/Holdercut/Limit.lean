module

public import SpontaneousStochasticity.Holdercut.Finite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Homogenization.Sobolev.Foundations.H1Graph.Graph
import Homogenization.Sobolev.MatchedPair.ScaledPoincare
import SpontaneousStochasticity.Trace.CubeFaces
import SpontaneousStochasticity.Trace.Density

/-! # Passage of the common two-point estimate through an L² limit -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Filter Set
open SpontaneousStochasticity.Classical
open scoped ENNReal Topology

variable {d : ℕ}

private theorem subset_closure_of_ae {W T : Set (Vec d)} (hW : IsOpen W)
    (hT : ∀ᵐ x ∂volume.restrict W, x ∈ T) : W ⊆ closure T := by
  intro x hx
  by_contra hn
  let U := (closure T)ᶜ ∩ W
  have hU : IsOpen U := isClosed_closure.isOpen_compl.inter hW
  have hpos : 0 < (volume : Measure (Vec d)) U := hU.measure_pos volume ⟨x, hn, hx⟩
  have hzero : (volume.restrict W) U = 0 := by
    refine measure_mono_null (t := Tᶜ) ?_ (ae_iff.mp hT)
    exact fun z hz hzT => hz.1 (subset_closure hzT)
  rw [Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr inter_subset_right] at hzero
  exact hpos.ne' hzero

private theorem euclidean_dist_continuous (z : Vec d) :
    Continuous (fun x : Vec d => euclideanDist x z) := by
  simp only [euclideanDist_eq_norm_sub_ofVec]
  exact ((HilbertVec.continuousLinearEquivVec d).symm.continuous.sub continuous_const).norm

private theorem limit_uniformContinuousOn {T : Set (Vec d)} {f : Vec d → ℝ}
    {α A S : ℝ} (hα : 0 < α) (hS : 0 < S)
    (h : ∀ x ∈ T, ∀ z ∈ T, S * |f x - f z| ≤ A * euclideanDist x z ^ α) :
    UniformContinuousOn f T := by
  have hA : 0 ≤ max A 0 := le_max_right ..
  have hctrl : ∀ x z : Vec d, euclideanDist x z ≤ (d : ℝ) * dist x z := by
    intro x z
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec, dist_eq_norm]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  let w (t : ℝ) := (max A 0 / S) * ((d : ℝ) * t) ^ α
  have hw : Continuous w :=
    continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
      (fun _ => Or.inr hα.le))
  have hw0 : w 0 = 0 := by simp [w, Real.zero_rpow hα.ne']
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε => ?_
  have hwε : w 0 < ε := by rwa [hw0]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, w t < ε :=
    (hw.continuousAt.tendsto.eventually (gt_mem_nhds hwε))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ, hδ, fun x hx z hz hdist => ?_⟩
  rw [Real.dist_eq]
  have hdistle : |f x - f z| ≤ w (dist x z) := by
    calc
      _ ≤ (A / S) * euclideanDist x z ^ α := by
        have hh := h x hx z hz
        rw [mul_comm S] at hh
        exact ((le_div_iff₀ hS).2 hh).trans_eq (by ring)
      _ ≤ (max A 0 / S) * euclideanDist x z ^ α :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left ..) hS.le)
          (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (euclideanDist_nonneg _ _) (hctrl x z) hα.le)
        (div_nonneg hA hS.le)
  exact hdistle.trans_lt (hsmall (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    using hdist))

private theorem exists_limit_extension {T : Set (Vec d)} {f : Vec d → ℝ}
    (hu : UniformContinuousOn f T) {x : Vec d} (hx : x ∈ closure T) :
    ∃ c, Tendsto f (𝓝[T] x) (𝓝 c) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hC : Cauchy (𝓝[T] x) := cauchy_nhds.mono nhdsWithin_le_nhds
  have hmap : map (Subtype.val : T → Vec d) (comap Subtype.val (𝓝[T] x)) = 𝓝[T] x :=
    map_comap_of_mem (by simpa only [Subtype.range_coe] using self_mem_nhdsWithin)
  have hc : Cauchy (comap (Subtype.val : T → Vec d) (𝓝[T] x)) :=
    (isUniformInducing_val T).cauchy_map_iff.mp (hmap.symm ▸ hC)
  have hcf := hc.map (uniformContinuousOn_iff_restrict.mp hu)
  rw [show (T.domRestrict f) = f ∘ (Subtype.val : T → Vec d) from rfl, ← Filter.map_map, hmap] at hcf
  exact CompleteSpace.complete hcf

/-- A common Euclidean two-point estimate passes through strong L² convergence.
The open set W is the part of the target region V inside the equation's cube. -/
theorem holdercut_dense_extension {W V : Set (Vec d)} (hW : IsOpen W)
    (hWV : W ⊆ V) (hV : V ⊆ closure W)
    {f : ℕ → Vec d → ℝ} {u : Vec d → ℝ}
    (hf : Tendsto (fun n => eLpNorm (f n - u) 2 (volume.restrict W)) atTop (𝓝 0))
    {A : ℕ → ℝ} {a α S : ℝ} (hA : Tendsto A atTop (𝓝 a)) (hα : 0 < α) (hS : 0 < S)
    (hbound : ∀ n, ∀ x ∈ V, ∀ z ∈ V,
      S * |f n x - f n z| ≤ A n * euclideanDist x z ^ α) :
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict W] u ∧ ContinuousOn v V ∧
      ∀ x ∈ V, ∀ z ∈ V, S * |v x - v z| ≤ a * euclideanDist x z ^ α := by
  obtain ⟨n, hn, hconv⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hf).exists_seq_tendsto_ae
  let T := {x ∈ W | Tendsto (fun i => f (n i) x) atTop (𝓝 (u x))}
  have hT : ∀ᵐ x ∂volume.restrict W, x ∈ T := (ae_restrict_mem hW.measurableSet).and hconv
  have hTV : T ⊆ V := fun x hx => hWV hx.1
  have hVT : V ⊆ closure T := hV.trans
    (closure_minimal (subset_closure_of_ae hW hT) isClosed_closure)
  have hu : ∀ x ∈ T, ∀ z ∈ T, S * |u x - u z| ≤ a * euclideanDist x z ^ α := by
    intro x hx z hz
    exact le_of_tendsto_of_tendsto ((hx.2.sub hz.2).abs.const_mul S)
      ((hA.comp hn.tendsto_atTop).mul_const _) <|
      Eventually.of_forall fun i => hbound (n i) x (hTV hx) z (hTV hz)
  have hUC := limit_uniformContinuousOn hα hS hu
  let v := extendFrom T u
  have hc : ContinuousOn v V :=
    continuousOn_extendFrom hVT fun x hx => exists_limit_extension hUC (hVT hx)
  have heq : ∀ x ∈ T, v x = u x := extendFrom_extends hUC.continuousOn
  refine ⟨v, hT.mono heq, hc, ?_⟩
  have hTbound : ∀ x ∈ T, ∀ z ∈ T, S * |v x - v z| ≤ a * euclideanDist x z ^ α := by
    intro x hx z hz
    rw [heq x hx, heq z hz]
    exact hu x hx z hz
  have hright (z : Vec d) : Continuous (fun x => a * euclideanDist x z ^ α) :=
    continuous_const.mul ((euclidean_dist_continuous z).rpow_const (fun _ => Or.inr hα.le))
  have hleft (z : Vec d) :
      ContinuousOn (fun x => S * |v x - v z|) V :=
    continuousOn_const.mul ((hc.sub continuousOn_const).abs)
  intro x hx z hz
  have hfirst (y : Vec d) (hy : y ∈ T) :
      S * |v x - v y| ≤ a * euclideanDist x y ^ α :=
    ContinuousWithinAt.closure_le (hVT hx) ((hleft y x hx).mono hTV)
      (hright y).continuousAt.continuousWithinAt (fun w hw => hTbound w hw y hy)
  rw [abs_sub_comm (v x), euclideanDist_comm x]
  refine ContinuousWithinAt.closure_le (hVT hz) ((hleft x z hz).mono hTV)
    (hright x).continuousAt.continuousWithinAt ?_
  intro y hy
  rw [abs_sub_comm (v y), euclideanDist_comm y]
  exact hfirst y hy

private theorem oscillation_eq_l2 (Q : Set (Vec d))
    [IsFiniteMeasure (volumeMeasureOn Q)] (u : H1Function Q) :
    normalizedCubeOscillation Q u.toFun =
      ‖u.subAverage.toScalarL2‖ / Real.sqrt ((volume Q).toReal) := by
  rw [Homogenization.norm_toScalarL2_eq]
  have h : u.subAverage.toFun = fun x => u.toFun x - volumeAverage Q u.toFun := by
    funext x
    exact u.subAverage_apply x
  rw [h]
  exact Algsuperdiff.Section4.Support.normalizedL2On_eq_toReal_eLpNorm_div
    (h ▸ u.subAverage.memL2)

private theorem holdercut_estimate_datum_continuous {m : ℤ} {y : Vec d} (s : ℝ)
    (g : Vec d → Vec d) {u : H1Function (openCube y (3 ^ m))}
    {f : ℕ → H1Function (openCube y (3 ^ m))}
    (hf : Tendsto (fun n => (f n).toScalarL2) atTop (𝓝 u.toScalarL2)) :
    Tendsto (fun n => holdercutEstimateDatum m y s (f n).toFun g) atTop
      (𝓝 (holdercutEstimateDatum m y s u.toFun g)) := by
  let Q := openCube y (3 ^ m)
  let : IsFiniteMeasure (volumeMeasureOn Q) :=
    (Trace.trace_openCube_domain y (3 ^ m)).isFiniteMeasure_restrict_volume
  simp only [holdercutEstimateDatum, oscillation_eq_l2]
  exact ((H1Function.tendsto_toScalarL2_subAverage_of_tendsto_toScalarL2 hf).norm.div_const
    (Real.sqrt ((volume Q).toReal))).add_const _

/-- Step 3 of Appendix B on either region, preserving the datum, depth, and exponent. -/
theorem holdercut_limit {m : ℤ} {y : Vec d} {V : Set (Vec d)}
    (hV : V = openCube y (3 ^ (m - 1)) ∨ V = closure (openCube y (3 ^ m)))
    {u : H1Function (openCube y (3 ^ m))}
    {f : ℕ → H1Function (openCube y (3 ^ m))}
    (hf : Tendsto (fun n => (f n).toScalarL2) atTop (𝓝 u.toScalarL2))
    {s C K α : ℝ} (hα : 0 < α) (X : ℕ) (g : Vec d → Vec d)
    (hbound : ∀ i, ∃ v : Vec d → ℝ,
      v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] (f i).toFun ∧
      ∀ x ∈ V, ∀ z ∈ V,
        (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
          C * K * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            holdercutEstimateDatum m y s (f i).toFun g * euclideanDist x z ^ α) :
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] u.toFun ∧
      ContinuousOn v V ∧ ∀ x ∈ V, ∀ z ∈ V,
        (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
          C * K * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ α := by
  let Q := openCube y (3 ^ m)
  let W := V ∩ Q
  have hQ : IsOpen Q := (Trace.trace_openCube_domain y (3 ^ m)).isOpen
  have hW : IsOpen W := by
    rcases hV with h | h
    · exact (h ▸ (Trace.trace_openCube_domain y (3 ^ (m - 1))).isOpen).inter hQ
    · change IsOpen (V ∩ Q)
      rw [h, inter_eq_right.mpr subset_closure]
      exact hQ
  have hWV : V ⊆ closure W := by
    rcases hV with h | h
    · have hsub : openCube y (3 ^ (m - 1)) ⊆ Q := by
        rw [show Q = openCube y (3 ^ m) from rfl, openCube_eq_supBall y (by positivity),
          openCube_eq_supBall y (by positivity)]
        exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
          (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
      change V ⊆ closure (V ∩ Q)
      rw [h, inter_eq_left.mpr hsub]
      exact subset_closure
    · change V ⊆ closure (V ∩ Q)
      rw [h, inter_eq_right.mpr subset_closure]
  classical
  choose v hvae htwopoint using hbound
  have hLp : Tendsto (fun n => eLpNorm ((f n).toFun - u.toFun) 2
      (volume.restrict Q)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (f n).toFun) (fun n => (f n).memL2)
      u.toFun u.memL2).mp hf
  have hLpW : Tendsto (fun i => eLpNorm (v i - u.toFun) 2
      (volume.restrict W)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLp
      (fun _ => bot_le) fun i => ?_
    rw [eLpNorm_congr_ae ((hvae i).sub EventuallyEq.rfl)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
  exact holdercut_dense_extension hW inter_subset_left hWV hLpW
    ((holdercut_estimate_datum_continuous s g hf).const_mul _) hα (by positivity) htwopoint

/-- The continuous representative in Step 3 vanishes at every boundary point
when the solution has zero Sobolev trace. -/
theorem holdercut_zero_boundary {y : Vec d} {m : ℤ}
    (u : H10Function (openCube y (3 ^ m))) {v : Vec d → ℝ}
    (hv : ContinuousOn v (closure (openCube y (3 ^ m))))
    (he : v =ᵐ[volume.restrict (closure (openCube y (3 ^ m)) ∩ openCube y (3 ^ m))]
      u.toH1Function.toFun) :
    ∀ x ∈ closure (openCube y (3 ^ m)) \ openCube y (3 ^ m), v x = 0 := by
  rw [inter_eq_right.mpr subset_closure] at he
  exact fun _ hx => Trace.eq_zero_trace_openCube_boundary (by positivity) u hv he.symm hx.1 hx.2

end SpontaneousStochasticity.Holdercut
