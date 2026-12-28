module

public import SpontaneousStochasticity.PathResults.LocalizedResponse.Tests
public import SpontaneousStochasticity.PathResults.LocalizedResponse.Event
import SpontaneousStochasticity.Sharp.Flip.MeasurablePairing
import SpontaneousStochasticity.Sharp.Flip.Tails
import SpontaneousStochasticity.Sharp.Flip.HeatEnvelope
import SpontaneousStochasticity.Classical.CubeGeometry
import MarkovProcess.Path.Exhaustion

/-! # Removing the killing and the cutoff from the characteristic values -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

open Flip

variable {γ l a D R n : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)} {t : ℝ≥0} {χ : Vec d → ℝ}

private def plane (i : Fin d) (n R : ℝ) (x : Vec d) : ℂ :=
  Complex.exp (Complex.I * ↑(n*x i/R))

private theorem plane_norm (i : Fin d) (n R : ℝ) (x : Vec d) : ‖plane i n R x‖ = 1 := by
  simp [plane,Complex.norm_exp]

private theorem split_phase (i : Fin d) (n R : ℝ) (t : ℝ≥0) (L : Vec d → PathLaw d) (x : Vec d) :
    characteristic i n R t L x =
      plane i (-n) R x * ∫ w, plane i n R (w t) ∂(L x).toMeasure := by
  unfold characteristic plane
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem plane_int (i : Fin d) (n R : ℝ) (t : ℝ≥0) (μ : PathLaw d) :
    Integrable (fun w : ContinuousPath (Vec d) => plane i n R (w t)) μ.toMeasure := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold plane; fun_prop))
    1 (ae_of_all _ fun w => (plane_norm i n R (w t)).le)

private theorem measurable_char (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (i : Fin d) (n R : ℝ) (t : ℝ≥0) :
    Measurable (characteristic i n R t (livePathLawFor hd hg j ν)) := by
  let f := fun w : ContinuousPath (Vec d) => plane i n R (w t)
  have hc : Continuous f := by unfold f plane; fun_prop
  have hr := measurable_path_integral hd hg j ν (Complex.continuous_re.comp hc).measurable
  have hi := measurable_path_integral hd hg j ν (Complex.continuous_im.comp hc).measurable
  have hp : Measurable (plane i (-n) R) := by unfold plane; fun_prop
  convert hp.mul ((Complex.measurable_ofReal.comp hr).add
    ((Complex.measurable_ofReal.comp hi).mul (measurable_const (a := Complex.I)))) using 1
  funext x
  rw [split_phase]
  have h := plane_int i n R t (livePathLawFor hd hg j ν x)
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, f]
  have er : (∫ w, (plane i n R (w t)).re ∂(livePathLawFor hd hg j ν x).toMeasure) =
      (∫ w, plane i n R (w t) ∂(livePathLawFor hd hg j ν x).toMeasure).re := integral_re h
  have ei : (∫ w, (plane i n R (w t)).im ∂(livePathLawFor hd hg j ν x).toMeasure) =
      (∫ w, plane i n R (w t) ∂(livePathLawFor hd hg j ν x).toMeasure).im := integral_im h
  rw [er,ei,Complex.re_add_im]

private theorem char_bound (L : Vec d → PathLaw d) (i : Fin d) (n R : ℝ) (t : ℝ≥0) (x : Vec d) :
    ‖characteristic i n R t L x‖ ≤ 1 := by
  rw [split_phase, norm_mul, plane_norm, one_mul]
  exact (norm_integral_le_integral_norm _).trans (by simp [plane_norm])

/-- Absolute integrability holds for every pair of regular samples. -/
theorem response_integrable (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (i : Fin d) (n R : ℝ) (t : ℝ≥0) (ν : Ioi (0 : ℝ)) (j : regularPair d γ) :
    Integrable (responseData hd hg i n R t ν j) := by
  let u : OmegaReg d γ := ⟨j.1,j.2.1⟩
  let v : OmegaReg d γ := ⟨flipZero j.1,j.2.2⟩
  apply ((density_integrable (d := d) (R^2)).mul_const 2).mono'
  · exact ((Complex.measurable_ofReal.comp (density_measurable _)).mul
      ((measurable_char hd hg u ν i n R t).sub (measurable_char hd hg v ν i n R t))).aestronglyMeasurable
  filter_upwards with x
  unfold responseData
  dsimp only
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) (density_nonneg _ _)
  exact (add_le_add (char_bound _ _ _ _ _ _) (char_bound _ _ _ _ _ _)).trans (by norm_num)

private theorem cube_mono {l r : ℝ} (h : l ≤ r) :
    openCube (0 : Vec d) l ⊆ openCube 0 r := by
  intro x hx i hi
  obtain ⟨hl,hu⟩ := hx i hi
  exact ⟨by linarith, by linarith⟩

theorem cube_open (d : ℕ) {l : ℝ} (hl : 0 < l) : IsOpen (openCube (0 : Vec d) l) := by
  rw [Classical.openCube_eq_supBall _ hl]
  exact Metric.isOpen_ball

private theorem endpoint_error (hgood : Good hd hg ν l a t D j) (hl : 0 < l)
    (hχ : Continuous χ) (h01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ openCube 0 (l/3), χ x = 1) (i : Fin d) (n R : ℝ) (x : Vec d) :
    let L := livePathLawFor hd hg j ν
    let W := openCube (0 : Vec d) (l/9)
    ‖characteristic i n R t L x - (χ x : ℂ) * plane i (-n) R x *
      killedAt (openCube 0 l) L t (terminal χ i n R) x‖ ≤
      2 * γ^4 + Wᶜ.indicator (fun _ => (2 : ℝ)) x := by
  intro L W
  let Q := openCube (0 : Vec d) l
  let U := openCube (0 : Vec d) (l/3)
  let μ := (L x).toMeasure
  let A : Set (ContinuousPath (Vec d)) := {w | (t : ℝ≥0∞) < ContinuousPath.exitTime Q w}
  let E : Set (ContinuousPath (Vec d)) := {w | ContinuousPath.exitTime U w ≤ (t : ℝ≥0∞)}
  have hm : MeasurableSet A := measurableSet_lt measurable_const
    (ContinuousPath.measurable_exitTime Q (cube_open d hl))
  have he : MeasurableSet E := measurableSet_le
    (ContinuousPath.measurable_exitTime U (cube_open d (by positivity))) measurable_const
  let F := fun w : ContinuousPath (Vec d) => terminal χ i n R (w t)
  let f := fun w : ContinuousPath (Vec d) => plane i n R (w t)
  have hχ' (y) : ‖(χ y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h01 y).1]
    exact (h01 y).2
  have hF (w) : ‖F w‖ ≤ 1 := by
    change ‖(χ (w t) : ℂ) * plane i n R (w t)‖ ≤ 1
    rw [norm_mul,plane_norm,mul_one]
    exact hχ' _
  have hFi : Integrable F μ := Integrable.of_bound
    (Continuous.aestronglyMeasurable (by unfold F terminal; fun_prop)) 1 (ae_of_all _ hF)
  have hfi : Integrable f μ := plane_int i n R t (L x)
  have eq : killedAt Q L t (terminal χ i n R) x = ∫ w, A.indicator F w ∂μ := by
    rw [integral_indicator hm]
    simp only [killedAt, Real.toNNReal_coe, ENNReal.ofReal_coe_nnreal]
    rfl
  have hA (w) : ‖A.indicator F w‖ ≤ 1 := by
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]; exact hF w
    · simp [indicator_of_notMem hw]
  rw [eq, split_phase]
  by_cases hx : x ∈ W
  · rw [indicator_of_notMem (show x ∉ Wᶜ from fun h => h hx), add_zero,
      hone x (cube_mono (by linarith : l/9 ≤ l/3) hx), Complex.ofReal_one, one_mul,
      ← mul_sub, norm_mul, plane_norm, one_mul, ← integral_sub hfi (hFi.indicator hm)]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ w, E.indicator (fun _ => (2 : ℝ)) w ∂μ := by
        apply integral_mono (hfi.sub (hFi.indicator hm)).norm ((integrable_const _).indicator he)
        intro w
        by_cases hw : w ∈ E
        · rw [indicator_of_mem hw]
          exact (norm_sub_le ..).trans ((add_le_add (plane_norm i n R (w t)).le (hA w)).trans
            (by norm_num))
        have hs : (t : ℝ≥0∞) < ContinuousPath.exitTime U w := lt_of_not_ge hw
        have ha : w ∈ A := hs.trans_le (ContinuousPath.exitTime_mono
          (cube_mono (by linarith : l/3 ≤ l)) w)
        have hw' := hone _ (ContinuousPath.mem_of_lt_exitTime U w t hs)
        simp [indicator_of_notMem hw,indicator_of_mem ha,F,f,terminal,plane,hw']
      _ ≤ _ := by
        rw [integral_indicator_const _ he,smul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left
          (ENNReal.toReal_le_of_le_ofReal (by positivity) (hgood.exit x hx)) (by norm_num)
  · rw [indicator_of_mem (show x ∈ Wᶜ from hx)]
    have hb : ‖∫ w, A.indicator F w ∂μ‖ ≤ 1 :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono (hFi.indicator hm).norm (integrable_const 1) hA).trans (by simp))
    rw [← split_phase]
    apply (norm_sub_le ..).trans
    rw [norm_mul,norm_mul,plane_norm,mul_one]
    have hmul := (mul_le_of_le_one_left (norm_nonneg _) (hχ' x)).trans hb
    linarith [char_bound L i n R t x, show 0 ≤ γ^4 by positivity]

/-- The spatial integrand on the left side of the heat comparison. -/
@[expose] def pairing (l a t : ℝ) (L : Vec d → PathLaw d) (f g : Wave d) : Wave d :=
  fun x => g x * (killedAt (openCube 0 l) L t f x - dirichletHeat 0 l a f t x)

private theorem spatial_tail {l : ℝ} (hl : 0 < l) (hR : 0 < R)
    (htail : Spectrum.heatLaw d (R^2).toNNReal (openCube 0 (l/9))ᶜ ≤ ENNReal.ofReal (γ^4)) :
    ∫ x in (openCube (0 : Vec d) (l/9))ᶜ, density (R^2) x ≤ γ^4 := by
  have hm := (cube_open d (show 0 < l/9 by positivity)).measurableSet.compl
  rw [Spectrum.heatLaw, gaussian_product_density _ (sq_pos_of_pos hR),
    withDensity_apply _ hm, ← ofReal_integral_eq_lintegral_ofReal (density_integrable _).restrict
      (ae_of_all _ (density_nonneg _))] at htail
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htail

private theorem weighted_bound {l : ℝ} (hl : 0 < l) (hR : 0 < R)
    (htail : Spectrum.heatLaw d (R^2).toNNReal (openCube 0 (l/9))ᶜ ≤ ENNReal.ofReal (γ^4))
    {F : Wave d} (h : ∀ x, ‖F x‖ ≤ density (R^2) x *
      ((2 * γ^4 + (openCube 0 (l/9))ᶜ.indicator (fun _ => (2 : ℝ)) x) +
       (2 * γ^4 + (openCube 0 (l/9))ᶜ.indicator (fun _ => (2 : ℝ)) x))) :
    ‖∫ x, F x‖ ≤ 8*γ^4 := by
  let S := (openCube (0 : Vec d) (l/9))ᶜ
  have hm := (cube_open d (show 0 < l/9 by positivity)).measurableSet.compl
  have hi := density_integrable (d := d) (R^2)
  have ha := hi.mul_const (4*γ^4)
  have hb := (hi.mul_const 4).indicator hm
  refine (norm_integral_le_of_norm_le (ha.add hb) (ae_of_all _ fun x => (h x).trans ?_)).trans ?_
  · change _ ≤ density (R^2) x * (4*γ^4) + S.indicator (fun y => density (R^2) y * 4) x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem hx]; exact le_of_eq (by ring)
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]; exact le_of_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_add ha hb, integral_indicator hm, integral_mul_const, integral_mul_const,
      density_integral_one _ (sq_pos_of_pos hR)]
    linarith [spatial_tail hl hR htail]

/-- Step 1 of Lemma 9.8 for the difference of the two laws.
The reference heat evolutions cancel pointwise. -/
theorem localize (hl : 0 < l) (hR : 0 < R)
    (htail : Spectrum.heatLaw d (R^2).toNNReal (openCube 0 (l/9))ᶜ ≤ ENNReal.ofReal (γ^4))
    (hχ : interiorTest (openCube 0 l) χ) (h01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ openCube 0 (l/3), χ x = 1) (i : Fin d) (n : ℝ)
    (j : regularPair d γ)
    (hu : Good hd hg ν l a t D ⟨j.1,j.2.1⟩) (hv : Good hd hg ν l a t D ⟨flipZero j.1,j.2.2⟩) :
    let Q := openCube (0 : Vec d) l
    let B := fun w => pairing l a t (livePathLawFor hd hg w ν) (terminal χ i n R) (initial χ i n R)
    let U := B ⟨j.1,j.2.1⟩
    let V := B ⟨flipZero j.1,j.2.2⟩
    IntegrableOn U Q → IntegrableOn V Q →
    ‖(∫ x, responseData hd hg i n R t ν j x) - ((∫ x in Q, U x) - ∫ x in Q, V x)‖ ≤ 8*γ^4 := by
  intro Q B U V hU hV
  have hm := (cube_open d hl).measurableSet
  have hi : IntegrableOn (fun x => U x - V x) Q := hU.sub hV
  rw [← integral_sub hU hV, ← integral_indicator hm, ← integral_sub
    (response_integrable hd hg i n R t ν j) (hi.integrable_indicator hm)]
  apply weighted_bound hl hR htail
  intro x
  have e : Q.indicator (fun y => U y - V y) x = U x - V x := by
    by_cases hx : x ∈ Q
    · exact indicator_of_mem hx _
    have hz : χ x = 0 := by
      by_contra hn
      exact hx (hχ.2.2 (subset_closure (show x ∈ Function.support χ from hn)))
    simp [indicator_of_notMem hx,U,V,B,pairing,initial,hz]
  rw [e]
  have h₁ := endpoint_error hu hl hχ.1.continuous h01 hone i n R x
  have h₂ := endpoint_error hv hl hχ.1.continuous h01 hone i n R x
  have h := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
    (density_nonneg (R^2) x)
  refine le_trans (le_of_eq ?_) h
  rw [← Real.norm_of_nonneg (density_nonneg (R^2) x), ← Complex.norm_real, ← norm_mul]
  congr 1
  simp only [U,V,B,pairing,responseData,initial,plane,neg_mul,neg_div,Complex.ofReal_neg,
    Complex.ofReal_mul,mul_neg]
  ring

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
