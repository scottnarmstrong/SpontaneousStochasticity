module

public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# An interior smoothing radius on a cube

A product of normalized distances to opposite faces supplies a smooth
interior radius. Its negative powers of order less than one are integrable
because the factors separate by coordinate.
-/

public section

namespace SpontaneousStochasticity.Trace

open MeasureTheory Set Homogenization
open scoped ENNReal

variable {d : ℕ}

/-- A smooth radius bounded by half the distance to every face. -/
@[expose] noncomputable def traceCubeSmoothingScale (z : Vec d) (r : ℝ) (x : Vec d) : ℝ :=
  (r / 2) * ∏ j, ((x j - (z j - r / 2)) / r * ((z j + r / 2) - x j) / r)

theorem contDiff_traceCubeSmoothingScale (z : Vec d) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (traceCubeSmoothingScale z r) := by
  unfold traceCubeSmoothingScale
  fun_prop

private theorem trace_cube_scale_fac_pos {z x : Vec d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ openCube z r) (j : Fin d) :
    0 < (x j - (z j - r / 2)) / r * ((z j + r / 2) - x j) / r := by
  have hj := mem_univ_pi.mp hx j
  exact div_pos (mul_pos (div_pos (sub_pos.mpr hj.1) hr) (sub_pos.mpr hj.2)) hr

theorem traceCubeSmoothingScale_pos {z x : Vec d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ openCube z r) : 0 < traceCubeSmoothingScale z r x :=
  mul_pos (half_pos hr) (Finset.prod_pos fun j _ => trace_cube_scale_fac_pos hr hx j)

private theorem trace_cube_scale_fac_le {z x : Vec d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ openCube z r) (j : Fin d) :
    (x j - (z j - r / 2)) / r * ((z j + r / 2) - x j) / r ≤ 1 := by
  have hj := mem_univ_pi.mp hx j
  rw [mul_div_assoc]
  calc
    _ ≤ 1 * (((z j + r / 2) - x j) / r) := mul_le_mul_of_nonneg_right
      ((div_le_one hr).2 (by linarith only [hj.2])) (div_nonneg (sub_pos.mpr hj.2).le hr.le)
    _ ≤ 1 := by rw [one_mul]; exact (div_le_one hr).2 (by linarith only [hj.1])

theorem traceCubeSmoothingScale_le_half_face_distances {z x : Vec d}
    {r : ℝ} (hr : 0 < r) (hx : x ∈ openCube z r) (j : Fin d) :
    traceCubeSmoothingScale z r x ≤ (x j - (z j - r / 2)) / 2 ∧
    traceCubeSmoothingScale z r x ≤ ((z j + r / 2) - x j) / 2 := by
  classical
  have hj := mem_univ_pi.mp hx j
  unfold traceCubeSmoothingScale
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
  have hprod : ∏ k ∈ Finset.univ.erase j,
      ((x k - (z k - r / 2)) / r * ((z k + r / 2) - x k) / r) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ => (trace_cube_scale_fac_pos hr hx k).le)
      (fun k _ => trace_cube_scale_fac_le hr hx k)
  have hle := mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (half_pos hr).le (trace_cube_scale_fac_pos hr hx j).le)
  rw [mul_one] at hle
  constructor
  · refine hle.trans ?_
    have h := mul_le_mul_of_nonneg_left (show (z j + r / 2) - x j ≤ r by
      linarith only [hj.1]) (sub_pos.mpr hj.1).le
    rw [show r / 2 * ((x j - (z j - r / 2)) / r * (z j + r / 2 - x j) / r) =
        (x j - (z j - r / 2)) * (z j + r / 2 - x j) / (2 * r) by
      field_simp]
    apply (div_le_iff₀ (by positivity : 0 < 2 * r)).2
    nlinarith only [h]
  · refine hle.trans ?_
    have h := mul_le_mul_of_nonneg_right (show x j - (z j - r / 2) ≤ r by
      linarith only [hj.2]) (sub_pos.mpr hj.2).le
    rw [show r / 2 * ((x j - (z j - r / 2)) / r * (z j + r / 2 - x j) / r) =
        (x j - (z j - r / 2)) * (z j + r / 2 - x j) / (2 * r) by
      field_simp]
    apply (div_le_iff₀ (by positivity : 0 < 2 * r)).2
    nlinarith only [h]

theorem trace_closedBall_smoothingScale_subset {z x : Vec d} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ openCube z r) :
    Metric.closedBall x (traceCubeSmoothingScale z r x) ⊆ openCube z r := by
  intro y hy
  rw [Metric.mem_closedBall, dist_pi_le_iff (traceCubeSmoothingScale_pos hr hx).le] at hy
  refine mem_univ_pi.mpr fun j => ?_
  have h := hy j
  rw [Real.dist_eq, abs_le] at h
  have hj := mem_univ_pi.mp hx j
  obtain ⟨hl, hu⟩ := traceCubeSmoothingScale_le_half_face_distances hr hx j
  exact ⟨by linarith only [hj.1, hl, h.1], by linarith only [hj.2, hu, h.2]⟩

theorem traceCubeSmoothingScale_zero_boundary {z x : Vec d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ closure (openCube z r)) (hxQ : x ∉ openCube z r) :
    traceCubeSmoothingScale z r x = 0 := by
  classical
  have hxcl : ∀ j, x j ∈ Icc (z j - r / 2) (z j + r / 2) := by
    have h := hx
    rw [openCube, closure_pi_set, mem_univ_pi] at h
    intro j
    have hj := h j
    rwa [closure_Ioo (by linarith only [hr] : z j - r / 2 ≠ z j + r / 2)] at hj
  rw [openCube, mem_univ_pi, not_forall] at hxQ
  obtain ⟨j, hj⟩ := hxQ
  have he : x j = z j - r / 2 ∨ x j = z j + r / 2 := by
    rcases (hxcl j).1.eq_or_lt with he | h
    · exact Or.inl he.symm
    · exact Or.inr (le_antisymm (hxcl j).2 (le_of_not_gt (fun hm => hj ⟨h, hm⟩)))
  have hz : (x j - (z j - r / 2)) / r * ((z j + r / 2) - x j) / r = 0 := by
    rcases he with he | he <;> rw [he] <;> simp
  unfold traceCubeSmoothingScale
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]

private theorem trace_integrable_rpow_face_factor {a b k : ℝ} (hab : a < b)
    (hk : -1 < k) (hk0 : k ≤ 0) :
    IntegrableOn (fun t => ((t - a) * (b - t)) ^ k) (Ioo a b) := by
  let m := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith only [hab]
  have hmb : m < b := by dsimp [m]; linarith only [hab]
  have h₀ : IntervalIntegrable (fun t : ℝ => t ^ k) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' hk
  have hl : IntervalIntegrable (fun t => (t - a) ^ k) volume a b := by
    convert h₀.comp_sub_right a using 1 <;> ring_nf
  have hu : IntervalIntegrable (fun t => (b - t) ^ k) volume a b := by
    convert (h₀.comp_sub_left b).symm using 1 <;> ring_nf
  have hsum : Ioo a b = Ioc a m ∪ Ioo m b := by
    ext x
    simp only [mem_Ioo, mem_Ioc, mem_union]
    constructor
    · intro h
      rcases le_or_gt x m with hxm | hxm
      · exact Or.inl ⟨h.1, hxm⟩
      · exact Or.inr ⟨hxm, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans_lt hmb⟩
      · exact ⟨ham.trans h.1, h.2⟩
  rw [hsum]
  apply IntegrableOn.union
  · have hbnd := (hl.1.mono_set (Ioc_subset_Ioc_right hmb.le)).mul_const ((b - m) ^ k)
    refine hbnd.mono' ?_ ?_
    · exact (continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub continuousOn_id) |>.rpow_const
          (fun t ht => Or.inl (mul_pos (sub_pos.mpr ht.1)
            (sub_pos.mpr (ht.2.trans_lt hmb))).ne') |>.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hta := sub_pos.mpr ht.1
      have hbt := sub_pos.mpr (ht.2.trans_lt hmb)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hta.le hbt.le) _),
        Real.mul_rpow hta.le hbt.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hmb)
        (sub_le_sub_left ht.2 _) hk0) (Real.rpow_nonneg hta.le _)
  · have hbnd := (hu.1.mono_set (show Ioo m b ⊆ Ioc a b from
        fun _ h => ⟨ham.trans h.1, h.2.le⟩)).const_mul ((m - a) ^ k)
    refine hbnd.mono' ?_ ?_
    · exact (continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub continuousOn_id) |>.rpow_const
          (fun t ht => Or.inl (mul_pos (sub_pos.mpr (ham.trans ht.1))
            (sub_pos.mpr ht.2)).ne') |>.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hta := sub_pos.mpr (ham.trans ht.1)
      have hbt := sub_pos.mpr ht.2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_nonneg hta.le hbt.le) _),
        Real.mul_rpow hta.le hbt.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ham)
        (sub_le_sub_right ht.1.le _) hk0) (Real.rpow_nonneg hbt.le _)

private theorem trace_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (k : ℝ)
    (hf : ∀ j ∈ s, 0 ≤ f j) : (∏ j ∈ s, f j) ^ k = ∏ j ∈ s, f j ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Real.mul_rpow (hf j (by simp))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem integrableOn_rpow_traceCubeSmoothingScale {z : Vec d} {r k : ℝ}
    (hr : 0 < r) (hk : -1 < k) (hk0 : k ≤ 0) :
    IntegrableOn (fun x => traceCubeSmoothingScale z r x ^ k) (openCube z r) := by
  let l (j : Fin d) := z j - r / 2
  let u (j : Fin d) := z j + r / 2
  let f (j : Fin d) (t : ℝ) := ((t - l j) * (u j - t)) ^ k * ((r ^ 2)⁻¹) ^ k
  have hf (j : Fin d) : IntegrableOn (f j) (Ioo (l j) (u j)) := by
    exact (trace_integrable_rpow_face_factor (show l j < u j by dsimp [l, u]; linarith)
      hk hk0).mul_const _
  have hp := (Integrable.fintype_prod hf).const_mul ((r / 2) ^ k)
  rw [← Measure.restrict_pi_pi] at hp
  refine hp.congr ?_
  have hQ : MeasurableSet (openCube z r) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  filter_upwards [ae_restrict_mem hQ] with x hx
  rw [traceCubeSmoothingScale, Real.mul_rpow (half_pos hr).le
    (Finset.prod_nonneg fun j _ => (trace_cube_scale_fac_pos hr hx j).le),
    trace_rpow_prod _ _ _ (fun j _ => (trace_cube_scale_fac_pos hr hx j).le)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  have hj := mem_univ_pi.mp hx j
  rw [show (x j - (z j - r / 2)) / r * (z j + r / 2 - x j) / r =
      (x j - l j) * (u j - x j) * (r ^ 2)⁻¹ by dsimp [l, u]; ring]
  exact (Real.mul_rpow (mul_nonneg (sub_pos.mpr hj.1).le (sub_pos.mpr hj.2).le)
    (inv_nonneg.mpr (sq_nonneg r))).symm

theorem memLp_rpow_traceCubeSmoothingScale {z : Vec d} {r k : ℝ}
    (hr : 0 < r) (hk : -1 < k * 2) (hk0 : k ≤ 0) :
    MemLp (fun x => traceCubeSmoothingScale z r x ^ k) 2 (volume.restrict (openCube z r)) := by
  have hQ : IsOpen (openCube z r) := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hs : ContinuousOn (fun x => traceCubeSmoothingScale z r x ^ k) (openCube z r) :=
    (contDiff_traceCubeSmoothingScale z r).continuous.continuousOn.rpow_const
      (fun _ hx => Or.inl (traceCubeSmoothingScale_pos hr hx).ne')
  apply (memLp_two_iff_integrable_sq (hs.aestronglyMeasurable hQ.measurableSet)).2
  refine (integrableOn_rpow_traceCubeSmoothingScale hr hk (by linarith only [hk0])).congr ?_
  filter_upwards [ae_restrict_mem hQ.measurableSet] with x hx
  rw [Real.rpow_mul (traceCubeSmoothingScale_pos hr hx).le, Real.rpow_two]

private theorem trace_cube_center_preimage (z : Vec d) (r : ℝ) :
    (fun x : Vec d => x - z) ⁻¹' openCube 0 r = openCube z r := by
  ext x
  rw [mem_preimage, openCube, openCube, mem_univ_pi, mem_univ_pi]
  refine forall_congr' fun j => ?_
  simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, zero_add, mem_Ioo]
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem trace_cube_scale_translate (z : Vec d) (r : ℝ) :
    traceCubeSmoothingScale z r = traceCubeSmoothingScale 0 r ∘ (fun x => x - z) := by
  funext x
  simp only [traceCubeSmoothingScale, Function.comp_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [Pi.sub_apply, Pi.zero_apply]
  ring

/-- The derivative of the radius is bounded independently of the cube center. -/
theorem exists_traceCubeSmoothingScale_fderiv_bound (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (z x : Vec d), x ∈ openCube z r →
      ‖fderiv ℝ (traceCubeSmoothingScale z r) x‖ ≤ B := by
  have hc : IsCompact (closure (openCube (0 : Vec d) r)) := by
    rw [SpontaneousStochasticity.Classical.closure_openCube_eq_supClosedBall 0 hr]
    exact isCompact_closedBall ..
  have hC := (contDiff_traceCubeSmoothingScale (0 : Vec d) r).continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max 0 B, le_max_left .., fun z x hx => ?_⟩
  have hx' : x - z ∈ openCube 0 r := by
    change x ∈ (fun u : Vec d => u - z) ⁻¹' openCube 0 r
    rwa [trace_cube_center_preimage]
  have hfd := ((contDiff_traceCubeSmoothingScale (0 : Vec d) r).differentiable
    (by simp) (x - z)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
  have hfd' : fderiv ℝ (traceCubeSmoothingScale 0 r ∘ (fun u => u - z)) x =
      fderiv ℝ (traceCubeSmoothingScale 0 r) (x - z) :=
    hfd.fderiv.trans (ContinuousLinearMap.comp_id _)
  rw [trace_cube_scale_translate, hfd']
  exact (hB _ (subset_closure hx')).trans (le_max_right ..)

/-- The inverse-radius `L²` norm depends only on the side length and dimension. -/
theorem traceCubeSmoothingScale_rpow_eLpNorm_translate (z : Vec d) {r k : ℝ}
    (hr : 0 < r) (hk : -1 < k * 2) (hk0 : k ≤ 0) :
    eLpNorm (fun x => traceCubeSmoothingScale z r x ^ k) 2 (volume.restrict (openCube z r)) =
      eLpNorm (fun x => traceCubeSmoothingScale (0 : Vec d) r x ^ k) 2
        (volume.restrict (openCube 0 r)) := by
  have hQ : MeasurableSet (openCube (0 : Vec d) r) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hT : MeasurePreserving (fun x : Vec d => x - z) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
  have hTR := hT.restrict_preimage hQ
  rw [trace_cube_center_preimage] at hTR
  rw [trace_cube_scale_translate]
  exact eLpNorm_comp_measurePreserving
    (memLp_rpow_traceCubeSmoothingScale (z := 0) hr hk hk0).aestronglyMeasurable hTR

end SpontaneousStochasticity.Trace
