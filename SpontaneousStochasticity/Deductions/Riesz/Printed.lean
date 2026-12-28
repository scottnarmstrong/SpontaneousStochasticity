module

public import SpontaneousStochasticity.Riesz.PotentialRange
public import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm
import SpontaneousStochasticity.Deductions.Riesz.Limit
import SpontaneousStochasticity.Riesz.BoundedLpDuality
import all SpontaneousStochasticity.Riesz.StationaryLpBound
import all SpontaneousStochasticity.Grad.BoundedSolve

/-! # Mean subtraction and Fatou's lemma for the projection in Lemma 4.4 -/

public section

namespace SpontaneousStochasticity.Deductions.Riesz

open SpontaneousStochasticity.Riesz MeasureTheory Homogenization EuclideanProjection
open TranslationSpectral Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Grad

/-- Bounded dual tests give the Euclidean constant on the zero-mean subspace. -/
private theorem centeredBounded
    (_hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P) {p : ℝ} (hp : 2 ≤ p)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hEucl : ∀ F : SpatialVectorL2 d, MemLp (⇑F) (ENNReal.ofReal p) volume →
      MemLp (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ∧
        eLpNorm (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (⇑F) (ENNReal.ofReal p) volume)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (hF : MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) (hrep : ⇑F =ᵐ[P.toMeasure] f)
    {A : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A)
    (hz : ∫ ω, F ω ∂P.toMeasure = 0) :
    MemLp (⇑(rieszStationaryMultiplier hP F)) (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm (⇑(rieszStationaryMultiplier hP F)) (ENNReal.ofReal p) P.toMeasure ≤
        C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (by linarith)
  let K := C.toReal * lpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure
  have hK : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg lpNorm_nonneg
  have he : ENNReal.ofReal K = C * eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure := by
    dsimp only [K]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC, ofReal_lpNorm hF]
  rw [← he]
  apply memLp_eLpNorm_le_of_riesz_bounded_dual_tests (rieszStationaryMultiplier hP F) hp hpq hK
  intro g hgm hg G hG
  obtain ⟨B, hB⟩ := hg

  let R (k : ℕ) := (k : ℝ) + 1
  have hr (k : ℕ) : R k ≠ 0 := by unfold R; positivity
  have hl : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim := pairingLimit hP F G hz R hr hl
  apply le_of_tendsto' hlim.abs
  intro k
  have heq : lpNorm f (ENNReal.ofReal p) P.toMeasure =
      lpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae hrep.symm)
  dsimp only [K]
  rw [← heq]
  exact abs_pairing_le _hd hP (hr k) hpq C hC hEucl F G hf hgm hrep hG hA hB

private theorem bounded
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P) {p : ℝ} (hp : 2 ≤ p)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (hF : MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure)
    {f : ShellSequence d → HilbertVec d} (hf : Measurable f) (hrep : ⇑F =ᵐ[P.toMeasure] f)
    {A : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A) :
    let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
    MemLp (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ≤
        euclideanGradientProjectionLpNorm d (ENNReal.ofReal p) *
          (eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure + ‖∫ ω, F ω ∂P.toMeasure‖ₑ) := by
  let m := ∫ ω, F ω ∂P.toMeasure
  let M := Lp.const 2 P.toMeasure m
  let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
  have hQ : Q M = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
    intro v hv
    rw [real_inner_comm]
    exact inner_const_potential_eq_zero hP hv m
  have hm : ⇑M =ᵐ[P.toMeasure] fun _ => m := Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := m)
  have hsub := (Lp.coeFn_sub F M).trans (hrep.sub hm)
  have hz : ∫ ω, (F - M) ω ∂P.toMeasure = 0 := by
    rw [integral_congr_ae (Lp.coeFn_sub F M)]
    change (∫ ω, F ω - M ω ∂P.toMeasure) = 0
    rw [integral_sub ((Lp.memLp F).integrable (by norm_num))
      ((Lp.memLp M).integrable (by norm_num)), integral_congr_ae hm, integral_const, probReal_univ,
      one_smul, sub_self]
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have hm' : MemLp (⇑M) (ENNReal.ofReal p) P.toMeasure :=
    (memLp_congr_ae hm).mpr (memLp_const _)
  have hsub' := (memLp_congr_ae (Lp.coeFn_sub F M)).mpr (hF.sub hm')
  have h := centeredBounded hd hP hp _
    (euclideanGradientProjectionLpNorm_lt_top hd h1 ENNReal.ofReal_lt_top).ne
    (euclideanGradientProjection_memLp_eLpNorm_le_LpNorm hd h1 ENNReal.ofReal_lt_top)
    (F - M) hsub' (hf.sub measurable_const) hsub
    (fun ω => (norm_sub_le (f ω) m).trans (add_le_add (hA ω) (le_refl ‖m‖))) hz
  rw [rieszStationaryMultiplier_eq_shellPotentialProjection, map_sub, hQ, sub_zero] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply mul_le_mul_right
  rw [eLpNorm_congr_ae (Lp.coeFn_sub F M)]
  apply (eLpNorm_sub_le h1.le).trans
  rw [eLpNorm_congr_ae hm, eLpNorm_const _ (zero_lt_one.trans h1).ne' (NeZero.ne _),
    measure_univ, ENNReal.one_rpow, mul_one]

/-- Truncation and Fatou retain the actual size of the mean. -/
theorem projectionWithMean
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P) {p : ℝ} (hp : 2 ≤ p)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (hF : MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure) :
    let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
    MemLp (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ≤
        euclideanGradientProjectionLpNorm d (ENNReal.ofReal p) *
          (eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure + ‖∫ ω, F ω ∂P.toMeasure‖ₑ) := by
  dsimp only
  let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
  obtain ⟨f, A, h, hf, hA, hnorm, ht⟩ := tendsto_Lp_riesz_normCut F
  have ht' : Tendsto (fun n => Q ((h n).toLp (f n))) atTop (𝓝 (Q F)) :=
    (Q.continuous.tendsto F).comp ht
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht').exists_seq_tendsto_ae
  let X (k : ℕ) := (h (φ k)).toLp (f (φ k))
  have hmean : Tendsto (fun k => ∫ ω, X k ω ∂P.toMeasure) atTop
      (𝓝 (∫ ω, F ω ∂P.toMeasure)) := by
    refine tendsto_integral_of_L1 _ (Lp.memLp F).aestronglyMeasurable
      (.of_forall fun k => (Lp.memLp (X k)).integrable (by norm_num)) ?_
    have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp (ht.comp hφ.tendsto_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun k => ?_)
    have hmeas := (Lp.memLp (X k)).aestronglyMeasurable.sub (Lp.memLp F).aestronglyMeasurable
    exact (eLpNorm_one_eq_lintegral_enorm hmeas).symm.le.trans
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  let C := euclideanGradientProjectionLpNorm d (ENNReal.ofReal p)
  let B := eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  have hc : C ≠ ∞ := (euclideanGradientProjectionLpNorm_lt_top hd h1 ENNReal.ofReal_lt_top).ne
  have hbound (k : ℕ) : eLpNorm (⇑(Q (X k))) (ENNReal.ofReal p) P.toMeasure ≤
      C * (B + ‖∫ ω, X k ω ∂P.toMeasure‖ₑ) := by
    let n := φ k
    have hm := (memLp_congr_ae (h n).coeFn_toLp).mpr
      (hF.mono (hf n).aestronglyMeasurable (ae_of_all _ (hnorm n)))
    refine (bounded hd hP hp _ hm (hf n) (h n).coeFn_toLp (hA n)).2.trans ?_
    rw [eLpNorm_congr_ae (h n).coeFn_toLp]
    exact mul_le_mul_right (add_le_add (eLpNorm_mono_ae (hf n).aestronglyMeasurable
      (ae_of_all _ (hnorm n))) le_rfl) _
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun k => (Lp.memLp (Q (X k))).aestronglyMeasurable) _ (Lp.memLp (Q F)).aestronglyMeasurable hae
  have hl := ENNReal.Tendsto.const_mul (a := C) (hmean.enorm.const_add B) (Or.inr hc)
  have he := hfatou.trans ((liminf_le_liminf (.of_forall hbound)).trans_eq hl.liminf_eq)
  exact ⟨he.trans_lt (ENNReal.mul_lt_top hc.lt_top
    (ENNReal.add_lt_top.mpr ⟨hF.eLpNorm_lt_top, enorm_lt_top⟩)), he⟩

/-- Lemma 4.4(iii). The stationary projection costs at most twice the
Euclidean norm at any finite order at least two, uniformly in the law. -/
theorem printedProjection
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P) {p : ℝ} (hp : 2 ≤ p)
    (F : Lp (HilbertVec d) 2 P.toMeasure) (hF : MemLp (⇑F) (ENNReal.ofReal p) P.toMeasure) :
    let Q := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule.starProjection
    MemLp (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ∧
      eLpNorm (⇑(Q F)) (ENNReal.ofReal p) P.toMeasure ≤
        (2 * euclideanGradientProjectionLpNorm d (ENNReal.ofReal p)) *
          eLpNorm (⇑F) (ENNReal.ofReal p) P.toMeasure := by
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  obtain ⟨hm, hb⟩ := projectionWithMean hd hP hp F hF
  refine ⟨hm, hb.trans ?_⟩
  rw [mul_comm 2, mul_assoc, two_mul]
  apply mul_le_mul_right
  refine add_le_add le_rfl ?_
  refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le h1.le)
  rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
  exact enorm_integral_le_lintegral_enorm _

end SpontaneousStochasticity.Deductions.Riesz
