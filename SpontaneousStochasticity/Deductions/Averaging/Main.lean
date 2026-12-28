module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
import SpontaneousStochasticity.PathResults.FreeResponse.Average
import SpontaneousStochasticity.Sharp.Green.Duality
import SpontaneousStochasticity.PathResults.FreeResponse.Data

/-! # Gaussian averages of the free response -/

public section

namespace SpontaneousStochasticity.Deductions.Averaging

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

open PathResults PathResults.FreeResponse Spectrum

noncomputable section

variable {d : ℕ} {γ : ℝ}

variable {A n R l C t c : ℝ} {χ : Vec d → ℝ} {i : Fin d} {j : ShellSequence d}
variable {P : ProbabilityMeasure (ShellSequence d)}

private def speed (i : Fin d) (R t : ℝ) (j : ShellSequence d) (p : Cylinder d) :=
  base R t p * |Sharp.drift j p.2.1 i|

private theorem speed_mean (hP : ShellLaw d γ c P) (hd : 1 ≤ d) (i : Fin d)
    (hR : 0 < R) (ht : 0 < t) (S : Set (Cylinder d)) :
    Integrable (fun j => ∫ p in S, speed i R t j p ∂cyl d t) P.toMeasure ∧
    (∫ j, ∫ p in S, speed i R t j p ∂cyl d t ∂P.toMeasure) ≤
      (∫ p in S, base R t p ∂cyl d t) * (d*12 : ℝ) := by
  let F (z : ShellSequence d × Cylinder d) := speed i R t z.1 z.2
  have hm : Measurable F := ((base_meas d R t).comp measurable_snd).mul
    ((measurable_drift_joint i).comp (measurable_fst.prodMk measurable_snd.snd.fst)).abs
  have hi := (base_mass d hR ht).1.restrict (s := S)
  have ha (p : Cylinder d) := drift_moment hP hd (n := 1) le_rfl p.2.1 i
  simp only [pow_one, Nat.cast_one, mul_one] at ha
  have hb (p : Cylinder d) : (∫ j, ‖F (j,p)‖ ∂P.toMeasure) ≤ base R t p * (d*12 : ℝ) := by
    have hp : 0 ≤ base R t p := weight_pos ..
    simp only [F, speed, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_abs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ha p).2 hp
  have hj : Integrable F (P.toMeasure.prod ((cyl d t).restrict S)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun p =>
      (ha p).1.const_mul (base R t p), ?_⟩
    refine (hi.mul_const (d*12 : ℝ)).mono'
      (hm.norm.stronglyMeasurable.integral_prod_left' (μ := P.toMeasure)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hb p
  refine ⟨hj.integral_prod_left, ?_⟩
  change (∫ j, ∫ p in S, F (j,p) ∂cyl d t ∂P.toMeasure) ≤ _
  rw [integral_integral_swap hj, ← integral_mul_const]
  exact integral_mono hj.integral_prod_right (hi.mul_const _) fun p =>
    (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans (hb p))

private theorem dominates (ht : 0 < t) :
    ∀ᵐ p ∂cyl d t, ‖kernel i n R t j p‖ ≤ speed i R t j p := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := pairVol d)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t)))] with p hs
  have hp : 0 ≤ base R t p := weight_pos ..
  simp only [kernel, variationKernel, norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_assoc (Real.exp _), abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Flip.density_nonneg ..)]
  rw [← mul_assoc]
  change Real.exp _ * base R t p * _ ≤ _
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp (decay_le n ht hs.2)) (abs_nonneg _)

private theorem speed_int (hR : 0 < R) (ht : 0 < t)
    (hj : Integrable (energy i R t j) (cyl d t)) :
    Integrable (speed i R t j) (cyl d t) := by
  have hm : Measurable (speed i R t j) := (base_meas d R t).mul
    ((measurable_drift_joint i).comp (measurable_const.prodMk measurable_snd.fst)).abs
  apply (hj.add (base_mass d hR ht).1).mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  have hp : 0 ≤ base R t p := weight_pos ..
  simp only [speed, energy, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_abs]
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|Sharp.drift j p.2.1 i| - 1)]) hp

/-- The weighted Cauchy–Schwarz step for integral Minkowski. -/
private theorem weighted (hR : 0 < R) (ht : 0 < t)
    (hj : Integrable (energy i R t j) (cyl d t)) :
    (∫ p, speed i R t j p ∂cyl d t)^2 ≤ t * cost i R t j := by
  let I := ∫ p, speed i R t j p ∂cyl d t
  obtain ⟨hb, he⟩ := base_mass d hR ht
  have h := integral_mono ((speed_int hR ht hj).const_mul (2*I*t))
    ((hb.const_mul (I^2)).add (hj.const_mul (t^2))) (fun p => by
      simp only [Pi.add_apply, speed, energy]
      nlinarith only [mul_nonneg (show 0 ≤ base R t p from weight_pos ..)
        (sq_nonneg (I - t * |Sharp.drift j p.2.1 i|))])
  simp only [Pi.add_apply] at h
  rw [integral_add (hb.const_mul _) (hj.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, he] at h
  change 2*I*t*I ≤ I^2*t + t^2 * cost i R t j at h
  change I^2 ≤ _
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

/-- Minkowski in the sample variable with stationary second moment. -/
private theorem variation_second (hP : ShellLaw d γ c P) (hd : 1 ≤ d) (i : Fin d)
    (ht : 0 < t) (hn : n ∈ ({1, 2} : Set ℝ)) (hR : 1 ≤ R) :
    Integrable (fun j => ‖firstVariation i n R t j‖^2) P.toMeasure ∧
    (∫ j, ‖firstVariation i n R t j‖^2 ∂P.toMeasure) ≤ (4*t*(d*24 : ℝ))^2 := by
  have hr := zero_lt_one.trans_le hR
  obtain ⟨ha, hi, he⟩ := mean_cost hP hd i hr ht
  have hb : ∀ᵐ j ∂P.toMeasure, ‖firstVariation i n R t j‖^2 ≤ 16*t*cost i R t j := by
    filter_upwards [ha] with j hj
    rw [first_eq (integrable_variation n hr ht hj), norm_mul, mul_pow]
    have hs := speed_int hr ht hj
    have hk := norm_integral_le_of_norm_le hs (dominates (i := i) (j := j) (n := n) ht)
    apply mul_le_mul (show ‖pref n R‖^2 ≤ 16 by nlinarith [pref_bound hn hR, norm_nonneg (pref n R)])
      ((pow_le_pow_left₀ (norm_nonneg _) hk 2).trans (weighted hr ht hj)) (sq_nonneg _)
      (by norm_num) |>.trans_eq
    ring
  have hi' := (hi.const_mul (16*t)).mono'
    ((measurable_variation i n R t).norm.pow_const 2).aestronglyMeasurable
    (hb.mono fun j h => by simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using h)
  refine ⟨hi', (integral_mono_ae hi' (hi.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16*t)).trans_eq (by ring)

private theorem exceptional {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {B : Set X} {f : X → ℝ} {K : ℝ} (hk : 0 < K)
    (hc : 0 < C) (hg : 0 < γ) (hp : μ B ≤ ENNReal.ofReal (C * γ^4))
    (hf : Integrable f μ) (hs : Integrable (fun x => f x ^ 2) μ)
    (he : (∫ x, f x ^ 2 ∂μ) ≤ K^2) :
    (∫ x in B, 2 + f x ∂μ) ≤ 2*(C*γ^4) + K*Real.sqrt C*γ^2 := by
  let b := Real.sqrt C * γ^2
  have hb : 0 < b := by unfold b; positivity
  have hm : μ.real B ≤ C*γ^4 := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hm' : μ.real B ≤ b^2 := by
    unfold b
    rw [mul_pow, Real.sq_sqrt hc.le, ← pow_mul]
    exact hm
  have hi := hs.restrict (s := B)
  have h := integral_mono (hf.restrict.const_mul (2*b*K))
    ((hi.const_mul (b^2)).add (integrable_const (K^2))) (fun x => by
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (b*f x-K)])
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, setIntegral_const, smul_eq_mul] at h
  have h1 := (setIntegral_le_integral (s := B) hs (ae_of_all _ fun _ => sq_nonneg _)).trans he
  rw [integral_add (integrable_const _) hf.restrict, setIntegral_const, smul_eq_mul]
  refine add_le_add (by linarith only [hm]) ?_
  rw [mul_assoc K]
  change _ ≤ K*b
  apply le_of_mul_le_mul_left _ (show 0 < 2*b*K by positivity)
  nlinarith only [h, mul_le_mul_of_nonneg_left h1 (sq_nonneg b),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg K)]

private theorem interior (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (ht : 0 < t)
    (hv : variationIntegrable i n R t j)
    (hvel : ∀ x ∈ openCube 0 l, euclideanNorm (Sharp.drift j x) ≤ C * Real.sqrt (gaussianLogScale γ))
    (hb : ∀ s ∈ Icc 0 t, IntegrableOn (term j i n R l t χ s) (openCube 0 l))
    (hi : IntegrableOn (fun s => ∫ x in openCube 0 l, term j i n R l t χ s x) (Ioc 0 t)) :
    ‖2 * (∫ s in Ioc 0 t, ∫ x in openCube 0 l, term j i n R l t χ s x) -
      pref n R * (∫ p in inside d l, kernel i n R t j p ∂cyl d t)‖ ≤ localError d l C γ t := by
  have hk : Integrable (kernel i n R t j) (cyl d t) := hv.1
  have h := hk.restrict (s := inside d l)
  have he : (cyl d t).restrict (inside d l) =
      (volume.restrict (Ioc 0 t)).prod ((volume.restrict (openCube 0 l)).prod volume) := by
    rw [inside, cyl, pairVol, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_univ]
  rw [he] at h ⊢
  rw [integral_prod _ h, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi.const_mul _) (h.integral_prod_left.const_mul _), localError]
  apply (norm_setIntegral_le_of_norm_le_const_ae (C :=
    factor d C * γ^4 * (C * Real.sqrt (gaussianLogScale γ)) * l^d)
    (measure_Ioc_lt_top (μ := volume) (a := 0) (b := t)) _).trans_eq
  · rw [time_mass ht]
  filter_upwards [ae_time t, h.prod_right_ae] with s hs hk'
  rw [integral_prod _ hk', ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hb s (Ioo_subset_Icc_self hs)).const_mul _) (hk'.integral_prod_left.const_mul _)]
  have hf := Green.finite_cube (0 : Vec d) l
  have hq : volume (openCube (0 : Vec d) l) < ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_lt_top _ _
  apply (norm_setIntegral_le_of_norm_le_const hq (fun x hx =>
    pointwise heat w i ht hs j x hx (hvel x hx))).trans_eq
  rw [Green.cube_size _ w.hl]

private theorem localized (heat : dirichletHeatStmt)
    {χ : Vec d → ℝ} (w : Window d n R l γ C χ) (hA : 1 ≤ A)
    (hl' : l ≤ 81*A * Real.sqrt (gaussianLogScale γ))
    (ht : t ∈ Ioc (0:ℝ) 9) (hg : γ ∈ Ioc (0:ℝ) 1)
    {i : Fin d} {j : ShellSequence d} (hj : Integrable (energy i R t j) (cyl d t))
    (hvel : ∀ x ∈ openCube 0 l, euclideanNorm (Sharp.drift j x) ≤ C * Real.sqrt (gaussianLogScale γ))
    (hb : ∀ s ∈ Icc 0 t, IntegrableOn (term j i n R l t χ s) (openCube 0 l))
    (hi : IntegrableOn (fun s => ∫ x in openCube 0 l, term j i n R l t χ s x) (Ioc 0 t))
    {Z : ℂ} (hz : ‖Z - 2 * (∫ s in Ioc 0 t, ∫ x in openCube 0 l, term j i n R l t χ s x)‖ ≤
      C * γ * gaussianLogScale γ ^ (9 + (d : ℝ)/2)) :
    ‖Z - firstVariation i n R t j‖ ≤
      goodConst d A C * rate d γ + 4 * (∫ p in (inside d l)ᶜ, speed i R t j p ∂cyl d t) := by
  have hv := integrable_variation n w.hR ht.1 hj
  have hk : Integrable (kernel i n R t j) (cyl d t) := hv.1
  have hm : MeasurableSet (inside d l) :=
    MeasurableSet.univ.prod ((cube_meas w.hl).prod MeasurableSet.univ)
  have he := interior heat w ht.1 hv hvel hb hi
  have hx := norm_integral_le_of_norm_le ((speed_int w.hR ht.1 hj).restrict (s := (inside d l)ᶜ))
    (ae_restrict_of_ae (dominates (n := n) ht.1))
  have he' := mul_le_mul (pref_bound w.freq w.rad.1) hx (norm_nonneg _) (by norm_num)
  rw [← norm_mul] at he'
  apply (norm_sub_le_norm_sub_add_norm_sub Z _ _).trans ((add_le_add hz (show
      ‖2 * (∫ s in Ioc 0 t, ∫ x in openCube 0 l, term j i n R l t χ s x) -
        firstVariation i n R t j‖ ≤ localError d l C γ t + 4 *
          (∫ p in (inside d l)ᶜ, speed i R t j p ∂cyl d t) from by
    rw [first_eq hv, ← integral_add_compl hm hk, mul_add, ← sub_sub]
    exact (norm_sub_le ..).trans (add_le_add he he'))).trans _)
  rw [mul_assoc C, goodConst]
  change C * rate d γ + _ ≤ _
  linarith only [local_rate d hA w.pos hg ht w.side hl', (gamma_rate d hg.1).trans' hg.1.le]

private def total (d : ℕ) (A C : ℝ) :=
  goodConst d A C + 72*(d*12 : ℝ) + 2*C + 36*(d*24 : ℝ)*Real.sqrt C

private theorem integrate_response {c A C n R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (hP : ShellLaw d γ c P)
    (hA : 1 ≤ A) (hC : 0 < C) (hR : 1 ≤ R)
    {t : ℝ≥0} (ht : (t : ℝ) ∈ Ioc (0:ℝ) 9)
    (ν : Ioi (0 : ℝ)) (i : Fin d) (hn : n ∈ ({1, 2} : Set ℝ))
    {E : Set (ShellSequence d)} (hE : MeasurableSet E) (hp : P.toMeasure Eᶜ ≤ ENNReal.ofReal (C * γ^4))
    {l : ℝ} (hl : 0 < l) (htail : SmallTail d R l γ)
    (hgood : ∀ j : regularPair d γ, j.1 ∈ E → Integrable (energy i R t j.1) (cyl d t) →
      ‖(∫ x, responseData hd hg i n R t ν j x) - firstVariation i n R t j.1‖ ≤
        goodConst d A C * rate d γ + 4 * (∫ p in (inside d l)ᶜ, speed i R t j.1 p ∂cyl d t)) :
    let S := regularPair d γ
    let μ := P.toMeasure.comap ((↑) : S → ShellSequence d)
    let Z := responseData hd hg i n R t ν
    let I := firstVariation i n R t
    let err := fun j : S => ‖(∫ x, Z j x) - I j.1‖
    Measurable I ∧ (∀ᵐ j ∂P.toMeasure, variationIntegrable i n R t j) ∧
    (∀ j, Integrable (Z j)) ∧ Integrable err μ ∧
    (∫ j, err j ∂μ) ≤ total d A C * γ * gaussianLogScale γ ^ (9 + (d : ℝ)/2) := by
  intro S μ Z I err
  have hr := zero_lt_one.trans_le hR
  obtain ⟨hm, _, hmp⟩ := regular_pair hP
  have hμ : IsProbabilityMeasure μ := by
    apply (Measure.isProbabilityMeasure_map_iff hmp.measurable.aemeasurable).mp
    rw [hmp.map_eq]
    infer_instance
  obtain ⟨ha, _, _⟩ := mean_cost hP (by omega : 1 ≤ d) i hr ht.1
  obtain ⟨hz, hzi, hzb⟩ := response_data hP hd hg i n R hr t ν
  have hI : Measurable I := measurable_variation i n R t
  have he : Measurable err := (hz.sub (hI.comp measurable_subtype_coe)).norm
  refine ⟨hI, ha.mono (fun _ h => integrable_variation n hr ht.1 h), hzi, ?_⟩
  let G := ((↑) : S → ShellSequence d) ⁻¹' E
  have hG : MeasurableSet G := hE.preimage measurable_subtype_coe
  have hp' : μ Gᶜ ≤ ENNReal.ofReal (C*γ^4) :=
    (hmp.measure_preimage hE.compl.nullMeasurableSet).le.trans hp

  let X := fun j : S => ∫ p in (inside d l)ᶜ, speed i R t j.1 p ∂cyl d t
  obtain ⟨hi, hx⟩ := speed_mean hP (by omega : 1 ≤ d) i hr ht.1 (inside d l)ᶜ
  have hix : Integrable X μ := hmp.integrable_comp_of_integrable hi
  have hex : (∫ j, X j ∂μ) ≤ 2*γ^4*t*(d*12 : ℝ) := by
    refine (hmp.integral_comp (MeasurableEmbedding.subtype_coe hm) (g := fun j => ∫ p in (inside d l)ᶜ, speed i R t j p ∂cyl d t)).le.trans ?_
    exact hx.trans (mul_le_mul_of_nonneg_right (exterior_base hr ht.1 hl htail) (by positivity))
  let f := fun j : S => ‖I j.1‖
  obtain ⟨hs, hs'⟩ := variation_second hP (by omega : 1 ≤ d) i ht.1 hn hR
  have hf2 : Integrable (fun j => f j ^ 2) μ := hmp.integrable_comp_of_integrable hs
  have hf : Integrable f μ := by
    apply (hf2.add (integrable_const 1)).mono' (hI.comp measurable_subtype_coe).norm.aestronglyMeasurable
    refine ae_of_all _ fun j => ?_
    change ‖‖I j.1‖‖ ≤ ‖I j.1‖^2 + 1
    rw [norm_norm]
    nlinarith [sq_nonneg (‖I j.1‖ - 1)]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ht0 := ht.1
  have hs2 : (∫ j, f j ^ 2 ∂μ) ≤ (4*t*(d*24 : ℝ))^2 := by
    change (∫ j : S, (fun x => ‖firstVariation i n R t x‖^2) j.1 ∂μ) ≤ _
    exact (hmp.integral_comp (MeasurableEmbedding.subtype_coe hm) (g := fun x => ‖firstVariation i n R t x‖^2)).le.trans hs'
  have hbad := exceptional (by positivity) hC hg.1 hp' hf hf2 hs2
  let K := goodConst d A C * rate d γ
  have hK := mul_nonneg (goodConst_pos d hA hC).le (hg.1.le.trans (gamma_rate d hg.1))
  have h1 := (integrable_const (μ := μ) K).add (hix.const_mul 4)
  have h2 := ((integrable_const (μ := μ) (2:ℝ)).add hf).indicator hG.compl
  have hu : ∀ᵐ j ∂μ, ‖err j‖ ≤ K + 4*X j + Gᶜ.indicator (fun j => 2 + f j) j := by
    filter_upwards [hmp.quasiMeasurePreserving.ae ha] with j hj
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    by_cases h : j ∈ G
    · rw [indicator_of_notMem (notMem_compl_iff.mpr h), add_zero]
      exact hgood j h hj
    rw [indicator_of_mem (mem_compl h)]
    have hx0 : 0 ≤ X j := integral_nonneg fun _ => mul_nonneg (weight_pos ..) (abs_nonneg _)
    exact (norm_sub_le ..).trans ((add_le_add (hzb j) le_rfl).trans
      (le_add_of_nonneg_left (add_nonneg hK (by positivity : 0 ≤ 4*X j))))
  have hie := (h1.add h2).mono' he.aestronglyMeasurable hu
  refine ⟨hie, (integral_mono_ae hie (h1.add h2) (hu.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  change Integrable (fun x => K + 4*X x) μ at h1
  change Integrable (Gᶜ.indicator (fun x => 2 + f x)) μ at h2
  change (∫ x, K + 4*X x + Gᶜ.indicator (fun y => 2 + f y) x ∂μ) ≤ _
  rw [integral_add h1 h2, integral_indicator hG.compl]
  rw [integral_add (integrable_const _) (hix.const_mul _), integral_const_mul (4:ℝ), integral_const,
    probReal_univ, one_smul]
  apply (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hex (by norm_num : (0:ℝ) ≤ 4))) hbad).trans
  have hg0 := hg.1
  have hg1 : γ ≤ 1 := by linarith [hg.2]
  have h4 := (pow_le_of_le_one hg0.le hg1 (by norm_num : 4 ≠ 0)).trans (gamma_rate d hg0)
  have h22 := (pow_le_of_le_one hg0.le hg1 (by norm_num : 2 ≠ 0)).trans (gamma_rate d hg0)
  have hx4 := mul_le_mul h4 ht.2 ht0.le (hg0.le.trans (gamma_rate d hg0))
  have hx2 := mul_le_mul h22 ht.2 ht0.le (hg0.le.trans (gamma_rate d hg0))
  rw [mul_assoc (total ..)]
  unfold total K
  change _ ≤ _ * rate d γ
  linarith only [mul_le_mul_of_nonneg_right hx4 hd'.le, mul_le_mul_of_nonneg_left h4 hC.le,
    mul_le_mul_of_nonneg_right hx2 (mul_nonneg hd'.le (Real.sqrt_nonneg C))]

/-- Lemma 9.8. The spatial average of the complex displacement response
agrees with the free first variation up to the stated mean error, uniformly
at frequencies one and two. -/
theorem flipResponse (heat : dirichletHeatStmt) (loc : localizedResponseStmt) :
    PathResults.flipResponseStmt := by
  intro d hd c hc
  obtain ⟨g, A, C, hA, hC, hloc⟩ := loc d hd c hc
  let g' : Ioc (0 : ℝ) (1/32) := ⟨min g.1 c, lt_min g.2.1 hc, (min_le_left ..).trans g.2.2⟩
  refine ⟨g', total d A C, by unfold total; have := goodConst_pos d hA hC; positivity, ?_⟩
  intro γ hγ P hP hg S μ
  obtain ⟨hm, hp, _⟩ := regular_pair hP
  refine ⟨hm, hp, ?_⟩
  intro t ht R hscale ν hν i n hn
  have hγ' : 0 < γ ∧ γ ≤ g.1 := ⟨hγ.1, hγ.2.trans (min_le_left ..)⟩
  have ht' : (t:ℝ) ∈ Ioc (0:ℝ) 9 :=
    ⟨ht, time_bound hc hg (hγ.2.trans (min_le_right ..)) t hscale⟩
  have hR : R ∈ Icc (1:ℝ) 3 := by
    have hh : Interfaces.Gauss.isGaussianTimeScale R 0 := hscale
    simp only [Interfaces.Gauss.isGaussianTimeScale, zpow_zero, zero_add, zpow_one] at hh
    exact ⟨hh.1, hh.2.le⟩
  obtain ⟨M, χ, hM, hχ, hb, hcore, hder, htail, E, hE, hprob, hresp⟩ :=
    hloc γ hγ' P hP t ht hscale ν hν i n hn
  obtain ⟨hl, hlu⟩ := side_bounds hA hR ht'.1 hM
  have w : Window d n R ((3:ℝ)^M) γ C χ :=
    ⟨hd, hn, hR, hl, hC, hχ, hb, hcore, hder, htail⟩
  refine integrate_response hd hg hP hA hC hR.1 ht' ν i hn hE hprob w.hl w.tail ?_
  intro j hj hi
  obtain ⟨_, hv, hs, hti, hz⟩ := hresp j hj
  exact localized heat w hA hlu ht' ⟨hg.1, by linarith [hg.2]⟩ hi hv hs hti hz

end

end SpontaneousStochasticity.Deductions.Averaging
