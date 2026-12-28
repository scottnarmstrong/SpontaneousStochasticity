module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.Localexit.GoodCube
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Pointwise control of a killed transition at a specified time -/

public section

namespace SpontaneousStochasticity.PathResults.Prescribed

open Homogenization Set Viscous MeasureTheory MarkovProcess
open scoped ENNReal NNReal

variable {d : ℕ} {a M h : ℝ} {y : Vec d} {f : Wave d}

private theorem smooth_lap (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (lap f) :=
  (Complex.ofRealCLM.contDiff.comp
    (contDiff_euclideanCoordLaplacian (Complex.reCLM.contDiff.comp hf))).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_euclideanCoordLaplacian (Complex.imCLM.contDiff.comp hf))).mul contDiff_const)

private theorem load_bound {Q : Set (Vec d)} (ho : IsOpen Q)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hb : ∀ x ∈ Q, ‖f x‖ ≤ M) :
    eLpNorm f ∞ (volume.restrict Q) ≤ ENNReal.ofReal M := by
  rw [eLpNorm_exponent_top hf.continuous.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (ae_restrict_of_forall_mem ho.measurableSet hb)

private theorem killed_bound {Q : Set (Vec d)} {L : Vec d → PathLaw d}
    (hM : 0 ≤ M) (hf : ∀ x ∈ Q, ‖f x‖ ≤ M) (s : ℝ) (x : Vec d) :
    ‖killedAt Q L s f x‖ ≤ M := by
  unfold killedAt
  refine (norm_setIntegral_le_of_norm_le_const (C := M) (measure_lt_top _ _) ?_).trans
    (mul_le_of_le_one_right hM measureReal_le_one)
  exact fun w hw => hf _ (ContinuousPath.mem_of_lt_exitTime Q w s.toNNReal hw)

/-- A test supported in the target gives a lower bound on the joint event
of membership in the target and strict survival up to the evaluation time. -/
theorem killed_le_event {Q : Set (Vec d)} {L : Vec d → PathLaw d} {z : Vec d}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hz : ∀ x, ¬euclideanDist x z ≤ 1/32 → f x = 0)
    (h : ℝ) (x : Vec d) :
    ENNReal.ofReal ‖killedAt Q L h f x‖ ≤ (L x).toMeasure
      {w | euclideanDist (w h.toNNReal) z ≤ 1/32 ∧
        (h.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime Q w} := by
  let T := {w : ContinuousPath (Vec d) | euclideanDist (w h.toNNReal) z ≤ 1/32}
  let S := {w : ContinuousPath (Vec d) | ENNReal.ofReal h < ContinuousPath.exitTime Q w}
  let μ := (L x).toMeasure
  have hm : MeasurableSet T :=
    (Localexit.isClosed_goodCubeBall z).measurableSet.preimage
      (ContinuousPath.continuous_eval h.toNNReal).measurable
  have he : killedAt Q L h f x = ∫ w in T ∩ S, f (w h.toNNReal) ∂μ := by
    rw [← Measure.restrict_restrict hm]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => hz _ hw)).symm
  rw [he]
  have hb : ‖∫ w in T ∩ S, f (w h.toNNReal) ∂μ‖ ≤ μ.real (T ∩ S) := by
    simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const (μ := μ)
      (f := fun w => f (w h.toNNReal)) (s := T ∩ S) (measure_lt_top _ _) (fun w _ => hf _)
  exact (ENNReal.ofReal_le_ofReal hb).trans_eq (ofReal_measureReal (measure_ne_top μ (T ∩ S)))

private theorem estimate {L : Vec d → PathLaw d} {G : Wave d → Wave d} {x : Vec d}
    (hx : x ∈ openCube y 1) (ha : 0 < a) (hh : 0 < h) (hah : a*h ≤ 4)
    (cmp : comparisonAtTime y 1 a h L G f)
    {K : ℝ} (hK : 0 ≤ K) (h0 : ∀ z ∈ openCube y 1, ‖G (lap f) z‖ ≤ K)
    (h1 : ‖G (lap (dirichletHeat y 1 a f h)) x‖ ≤ K)
    (h2 : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ openCube y 1,
      ‖G (lap (lap (dirichletHeat y 1 a f t))) z‖ ≤ K) :
    ‖killedAt (openCube y 1) L h f x - dirichletHeat y 1 a f h x‖ ≤ 6*a*K := by
  let Q := openCube y 1
  let F := dirichletHeat y 1 a f
  let u := fun s => killedAt Q L s (G (lap (lap (F (h-s))))) x
  have hi : ‖∫ s in Ioc 0 h, u s‖ ≤ K * h := by
    have hu : ∀ s ∈ Ioc 0 h, ‖u s‖ ≤ K :=
      fun s hs => killed_bound hK (h2 _ (sub_nonneg.mpr hs.2)) s x
    simpa only [Real.volume_real_Ioc, sub_zero, max_eq_left hh.le] using
      norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hu
  have he := (cmp.1 x hx).2
  rw [Pi.sub_apply] at he
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (killed_bound (L := L) hK h0 h x) ha.le)
    (mul_le_mul_of_nonneg_left h1 ha.le))
    (mul_le_mul_of_nonneg_left hi (sq_nonneg a))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hah (mul_nonneg ha.le hK)]

/-- Use the Green identity at the given start, with both Laplacians
bounded by the same constant. The comparison time satisfies a h ≤ 4. -/
theorem pointwise_error (green : greenOperatorStmt) (heat : dirichletHeatStmt)
    (point : pointwiseComparisonStmt) (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (ha : 0 < a)
    {G : Wave d → Wave d} (hG : greenDifference (openCube y 1) ν a (anchoredStream hg j) G)
    {E : ℝ} (hE : 0 ≤ E) (hn : greenNorm (openCube y 1) G ≤ ENNReal.ofReal (E / a))
    (hh : 0 < h) (hah : a*h ≤ 4) (hf : smoothTest (openCube y 1) f)
    (hM : 0 < M) (h1 : ∀ x, ‖lap f x‖ ≤ M) (h2 : ∀ x, ‖lap (lap f) x‖ ≤ M)
    {x : Vec d} (hx : x ∈ openCube y 1) :
    ‖killedAt (openCube y 1) (livePathLawFor hd hg j ν) h f x -
      dirichletHeat y 1 a f h x‖ ≤ 6 * E * M := by
  let Q := openCube y 1
  have ho : IsOpen Q := by
    unfold Q
    rw [SpontaneousStochasticity.Classical.openCube_eq_supBall y zero_lt_one]
    exact Metric.isOpen_ball
  have bound (g : Wave d) (hs : ContDiff ℝ (⊤ : ℕ∞) g) (hb : ∀ z ∈ Q, ‖g z‖ ≤ M) :
      ∀ z ∈ Q, ‖G g z‖ ≤ E / a * M := by
    have hl := load_bound ho hs hb
    have hm : MemLp g ∞ (volume.restrict Q) := hl.trans_lt ENNReal.ofReal_lt_top
    have hpt := ((green d hd y 1 ν a zero_lt_one ν.2 ha (anchoredStream hg j)
      (anchoredStream_continuous hg j).continuousOn
      (fun z _ => anchoredStream_skew hg j z)).2 G hG).2 g hm
    intro z hz
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ E/a*M)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul (div_nonneg hE ha.le)]
    exact (hpt.2.2.1 z hz).trans (mul_le_mul' hn hl)
  obtain ⟨_, _, hs, _, _, hk⟩ := heat d hd y 1 a zero_lt_one ha f hf
  have hb (n : ℕ) (hn : ∀ z, ‖lap^[n] f z‖ ≤ M)
      (hs' : ContDiff ℝ (⊤ : ℕ∞) (lap^[n] f)) (t : ℝ) (ht : 0 ≤ t) :
      ∀ z ∈ Q, ‖lap^[n] (dirichletHeat y 1 a f t) z‖ ≤ M := by
    intro z hz
    exact (((hk n).2 t ht).2.2.1 z (subset_closure hz)).trans
      (ENNReal.toReal_le_of_le_ofReal hM.le (load_bound ho hs' (fun w _ => hn w)))
  have cmp := point d hd γ hg j ν y 1 a zero_lt_one ha G hG h hh f hf
  refine (estimate hx ha hh hah cmp (K := E/a*M) (by positivity)
    (bound _ (smooth_lap hf.1) (fun z _ => h1 z))
    (bound _ (smooth_lap (hs h hh.le)) (hb 1 h1 (smooth_lap hf.1) h hh.le) x hx)
    (fun t ht => bound _ (smooth_lap (smooth_lap (hs t ht)))
      (hb 2 h2 (smooth_lap (smooth_lap hf.1)) t ht))).trans_eq ?_
  field_simp

end SpontaneousStochasticity.PathResults.Prescribed
