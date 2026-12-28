module

public import SpontaneousStochasticity.Markov.PathRestart
public import SpontaneousStochasticity.Interfaces.Markov
public import MarkovProcess.Path.Stopping
import SpontaneousStochasticity.Classical.Laplace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # From one-gap Laplace pairings to compact transition pairings -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory Pathtest ProbabilityTheory Set
open scoped BoundedContinuousFunction NNReal Topology

private noncomputable def markov_oneGapMean {d : ℕ} (L : Vec d → PathLaw d) (f : Vec d →ᵇ ℝ)
    (s : Fin 1 → ℝ) (x : Vec d) : ℝ :=
  ∫ w, pathTestProduct (fun _ : Fin 1 => f) w s ∂(L x).toMeasure

private theorem markov_oneGapMean_bound {d : ℕ} (L : Vec d → PathLaw d) (f : Vec d →ᵇ ℝ)
    (s : Fin 1 → ℝ) (x : Vec d) :
    ‖markov_oneGapMean L f s x‖ ≤ ‖f‖ := by
  simpa only [markov_oneGapMean, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (L x).toMeasure)
      (ae_of_all _ fun w => by simpa only [Fin.prod_univ_one] using
        norm_pathTestProduct_le (fun _ : Fin 1 => f) w s)

private theorem markov_oneGapMean_measurable_pair {d : ℕ} (L : Vec d → PathLaw d) (hL : Measurable L)
    (f : Vec d →ᵇ ℝ) :
    StronglyMeasurable (fun p : (Fin 1 → ℝ) × Vec d => markov_oneGapMean L f p.1 p.2) := by
  let Q := (selectedPathKernel L hL).prodMkLeft (Fin 1 → ℝ)
  have hc : Continuous (fun p : ((Fin 1 → ℝ) × Vec d) × ContinuousPath (Vec d) =>
      pathTestProduct (fun _ : Fin 1 => f) p.2 p.1.1) :=
    (continuous_pathTestProduct (fun _ : Fin 1 => f)).comp
      (continuous_snd.prodMk continuous_fst.fst)
  exact hc.stronglyMeasurable.integral_kernel_prod_right' (κ := Q)

private theorem markov_oneGapMean_continuous_time {d : ℕ} (L : Vec d → PathLaw d) (f : Vec d →ᵇ ℝ)
    (x : Vec d) : Continuous (fun s => markov_oneGapMean L f s x) := by
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro s
    exact ((continuous_pathTestProduct (fun _ : Fin 1 => f)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · intro s
    exact ae_of_all _ fun w => by
      simpa only [Fin.prod_univ_one] using norm_pathTestProduct_le (fun _ : Fin 1 => f) w s
  · exact integrable_const _
  · exact ae_of_all _ fun w => (continuous_pathTestProduct (fun _ : Fin 1 => f)).comp
      (continuous_const.prodMk continuous_id)

private theorem markov_laplace_path_fubini {d : ℕ} (P : PathLaw d)
    (lam : Fin 1 → ℝ) (hlam : ∀ i, 0 < lam i) (f : Vec d →ᵇ ℝ) :
    (∫ w, pathTest lam (fun _ : Fin 1 => f) w ∂P.toMeasure) =
      ∫ s in Ici 0, pathTestWeight lam s *
        ∫ w, pathTestProduct (fun _ : Fin 1 => f) w s ∂P.toMeasure := by
  let ν := (volume : Measure (Fin 1 → ℝ)).restrict (Ici 0)
  let W := pathTestWeight lam
  let G (p : ContinuousPath (Vec d) × (Fin 1 → ℝ)) :=
    W p.2 * pathTestProduct (fun _ : Fin 1 => f) p.1 p.2
  have hW : Integrable W ν := integrableOn_pathTestWeight lam hlam
  have hG : Integrable G (P.toMeasure.prod ν) := by
    refine ((integrable_const (μ := P.toMeasure) ‖f‖).mul_prod hW).mono'
      (((continuous_pathTestWeight lam).comp continuous_snd).mul
        (continuous_pathTestProduct (fun _ : Fin 1 => f))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖W p.2 * pathTestProduct (fun _ : Fin 1 => f) p.1 p.2‖ ≤ ‖f‖ * W p.2
    have hw : 0 ≤ W p.2 := (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hw, mul_comm ‖f‖]
    have hb := norm_pathTestProduct_le (fun _ : Fin 1 => f) p.1 p.2
    rw [Fin.prod_univ_one] at hb
    exact mul_le_mul_of_nonneg_left hb hw
  change (∫ w, (∫ s, G (w, s) ∂ν) ∂P.toMeasure) = _
  rw [← integral_prod G hG, integral_prod_symm G hG]
  simp_rw [G, integral_const_mul]
  rfl

private noncomputable def markov_timePair {d : ℕ} (L : Vec d → PathLaw d)
    (f g : Vec d →ᵇ ℝ) (s : Fin 1 → ℝ) : ℝ :=
  ∫ x, g x * markov_oneGapMean L f s x

private theorem markov_timePair_bound {d : ℕ} (L : Vec d → PathLaw d)
    (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) (s : Fin 1 → ℝ) :
    ‖markov_timePair L f g s‖ ≤ ∫ x, ‖g x‖ * ‖f‖ := by
  apply norm_integral_le_of_norm_le
    ((g.continuous.integrable_of_hasCompactSupport hg).norm.mul_const _)
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (markov_oneGapMean_bound L f s x) (norm_nonneg _)

private theorem markov_timePair_continuous {d : ℕ} (L : Vec d → PathLaw d) (hL : Measurable L)
    (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) : Continuous (markov_timePair L f g) := by
  apply continuous_of_dominated (bound := fun x => ‖g x‖ * ‖f‖)
  · intro s
    have h := (markov_oneGapMean_measurable_pair L hL f).comp_measurable
      ((measurable_const (a := s)).prodMk measurable_id)
    exact (g.continuous.stronglyMeasurable.mul h).aestronglyMeasurable
  · exact fun s => ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (markov_oneGapMean_bound L f s x) (norm_nonneg _)
  · exact (g.continuous.integrable_of_hasCompactSupport hg).norm.mul_const _
  · exact ae_of_all _ fun x => continuous_const.mul (markov_oneGapMean_continuous_time L f x)

private theorem markov_timePair_laplace {d : ℕ} (L : Vec d → PathLaw d) (hL : Measurable L)
    (f g : Vec d →ᵇ ℝ) (hg : HasCompactSupport g) (lam : Fin 1 → ℝ) (hlam : ∀ i, 0 < lam i) :
    (∫ s in Ici 0, pathTestWeight lam s * markov_timePair L f g s) =
      ∫ x, g x * (∫ w, pathTest lam (fun _ : Fin 1 => f) w ∂(L x).toMeasure) := by
  let ν := (volume : Measure (Fin 1 → ℝ)).restrict (Ici 0)
  let W := pathTestWeight lam
  let G (p : (Fin 1 → ℝ) × Vec d) := W p.1 * (g p.2 * markov_oneGapMean L f p.1 p.2)
  have hW : Integrable W ν := integrableOn_pathTestWeight lam hlam
  have hgI : Integrable g (volume : Measure (Vec d)) :=
    g.continuous.integrable_of_hasCompactSupport hg
  have hG : Integrable G (ν.prod volume) := by
    refine (hW.mul_prod (hgI.norm.mul_const ‖f‖)).mono'
      (((continuous_pathTestWeight lam).comp continuous_fst).stronglyMeasurable.mul
        ((g.continuous.comp continuous_snd).stronglyMeasurable.mul
          (markov_oneGapMean_measurable_pair L hL f))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hp : 0 ≤ W p.1 := (Real.exp_pos _).le
    rw [show G p = _ from rfl, norm_mul, norm_mul, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (markov_oneGapMean_bound L f p.1 p.2) (norm_nonneg _))
      hp
  calc
    _ = ∫ s, ∫ x, G (s, x) ∂volume ∂ν := by simp_rw [G, integral_const_mul, markov_timePair]; rfl
    _ = ∫ x, ∫ s, G (s, x) ∂ν ∂volume :=
      (integral_prod G hG).symm.trans (integral_prod_symm G hG)
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [markov_laplace_path_fubini _ lam hlam f, ← integral_const_mul (g x)]
      apply integral_congr_ae (ae_of_all _ fun s => ?_)
      change W s * (g x * markov_oneGapMean L f s x) = g x * (W s * markov_oneGapMean L f s x)
      ring

/-- Equality of the one-gap Laplace pairings at positive integer discounts
determines the compact transition pairings at every time. -/
theorem markov_compact_pairing_of_laplace {d : ℕ} (L R : Vec d → PathLaw d)
    (hL : Measurable L) (hR : Measurable R) (f g : Vec d →ᵇ ℝ)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hpair : ∀ n : ℕ+, let lam : Fin 1 → ℝ := fun _ => (n.val : ℝ)
      (∫ x, g x * (∫ w, pathTest lam (fun _ : Fin 1 => f) w ∂(L x).toMeasure)) =
        ∫ x, f x * (∫ w, pathTest lam (fun _ : Fin 1 => g) w ∂(R x).toMeasure)) :
    ∀ t : ℝ≥0, (∫ x, g x * (∫ w, f (w t) ∂(L x).toMeasure)) =
      ∫ x, f x * (∫ w, g (w t) ∂(R x).toMeasure) := by
  let A := markov_timePair L f g
  let B := markov_timePair R g f
  have hA := markov_timePair_continuous L hL f g hg
  have hB := markov_timePair_continuous R hR g f hf
  let Φ (s : Fin 1 → ℝ) := A s - B s
  have hΦ : Continuous Φ := hA.sub hB
  have hbound : ∃ C : ℝ, ∀ s ∈ Ici (0 : Fin 1 → ℝ), |Φ s| ≤ C := by
    refine ⟨(∫ x, ‖g x‖ * ‖f‖) + (∫ x, ‖f x‖ * ‖g‖), fun s _ => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (markov_timePair_bound L f g hg s)
      (markov_timePair_bound R g f hf s))
  have hz (discount : Fin 1 → ℕ+) :
      ∫ s in Ici 0, pathTestWeight (fun i => (discount i).val) s * Φ s = 0 := by
    let lam (i : Fin 1) : ℝ := (discount i).val
    have hlam (i : Fin 1) : 0 < lam i := Nat.cast_pos.mpr (discount i).pos
    have hW := integrableOn_pathTestWeight lam hlam
    have hInt (G : (Fin 1 → ℝ) → ℝ) (hG : Continuous G) (C : ℝ) (hC : ∀ s, ‖G s‖ ≤ C) :
        IntegrableOn (fun s => pathTestWeight lam s * G s) (Ici 0) := by
      refine (hW.mul_const C).mono' ((continuous_pathTestWeight lam).mul hG).aestronglyMeasurable
        (ae_of_all _ fun s => ?_)
      have hp : 0 ≤ pathTestWeight lam s := (Real.exp_pos _).le
      rw [norm_mul, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hC s) hp
    have hai := hInt A hA _ (markov_timePair_bound L f g hg)
    have hbi := hInt B hB _ (markov_timePair_bound R g f hf)
    change (∫ s in Ici 0, pathTestWeight lam s * (A s - B s)) = 0
    simp_rw [mul_sub]
    rw [integral_sub hai hbi, markov_timePair_laplace L hL f g hg lam hlam,
      markov_timePair_laplace R hR g f hf lam hlam]
    have hl : lam = fun _ => ((discount 0).val : ℝ) :=
      funext fun i => congrArg (fun n : ℕ+ => (n.val : ℝ)) (congrArg discount (Subsingleton.elim i 0))
    rw [hl, hpair (discount 0), sub_self]
  intro t
  have hzero := Classical.laplace_transform_uniqueness 1 Φ hΦ.continuousOn hbound hz
    (x := fun _ => (t : ℝ)) (fun _ => t.coe_nonneg)
  have he := sub_eq_zero.mp hzero
  simpa [A, B, markov_timePair, markov_oneGapMean, pathTestProduct, pathTestTime] using he

end SpontaneousStochasticity.Markov
