module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.PathResults.Pointwise.Green
import SpontaneousStochasticity.PathResults.GreenOperator.Main
import SpontaneousStochasticity.Sharp.Dyadic.Grid
import SpontaneousStochasticity.Viscous.Data.Series

/-! # The Green comparison at a specified starting point -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp.Dyadic PathResults
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ}

open PathResults.Pointwise

variable {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {r a h M : ℝ} {f : Wave d} {G : Wave d → Wave d}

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

private theorem sum_bound {N A D : ℝ} {u v : ℂ} {w : ℝ → ℂ}
    (ha : 0 < a) (hh : 0 < h) (hu : ‖u‖ ≤ N * A) (hv : ‖v‖ ≤ N * A)
    (hw : ∀ s ∈ Ioc 0 h, ‖w s‖ ≤ N * D) :
    ‖(a : ℂ) * u - (a : ℂ) * v + (a : ℂ)^2 * ∫ s in Ioc 0 h, w s‖ ≤
      N * (2*a * A + h*a^2 * D) := by
  have hi : ‖∫ s in Ioc 0 h, w s‖ ≤ N * D * h := by
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hw).trans ?_
    simp [Real.volume_real_Ioc, hh.le]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc
    _ ≤ a * (N * A) + a * (N * A) + a^2 * (N * D * h) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu ha.le)
        (mul_le_mul_of_nonneg_left hv ha.le)) (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
    _ = _ := by ring

/-- Apply the identity in Lemma 9.1 before estimating the two endpoint
terms and the time integral. This retains the prescribed initial point. -/
theorem point_bound (point : pointwiseComparisonStmt) (images : dirichletHeatStmt)
    (hd : 2 ≤ d) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G)
    {N A D : ℝ} (hN : 0 ≤ N) (hn : greenNorm (openCube z r) G ≤ ENNReal.ofReal N)
    (hh : 0 < h) (hf : smoothTest (openCube z r) f)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (h1 : ∀ y, ‖lap f y‖ ≤ A)
    (h2 : ∀ y, ‖lap (lap f) y‖ ≤ D) (hx : x ∈ openCube z r) :
    ‖killedAt (openCube z r) (livePathLawFor hd hg j ν) h f x -
      dirichletHeat z r a f h x‖ ≤ N * (2*a * A + h*a^2 * D) := by
  let U := openCube z r
  have ho : IsOpen U := cube_open _ hr
  have bound (g : Wave d) (hs : ContDiff ℝ (⊤ : ℕ∞) g) {M : ℝ} (hM : 0 ≤ M)
      (hb : ∀ y ∈ U, ‖g y‖ ≤ M) (y) (hy : y ∈ U) : ‖G g y‖ ≤ N * M := by
    have hm : MemLp g ∞ (volume.restrict U) := (load_bound ho hs hb).trans_lt ENNReal.ofReal_lt_top
    exact (green_bound GreenOperator.greenOperator hd hr ha hG hm hM hb hy).trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hN hn) hM)
  obtain ⟨_, _, hs, _, _, hk⟩ := images d hd z r a hr ha f hf
  have hb (n : ℕ) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ y, ‖lap^[n] f y‖ ≤ M)
      (hs' : ContDiff ℝ (⊤ : ℕ∞) (lap^[n] f)) (t : ℝ) (ht : 0 ≤ t) :
      ∀ y ∈ U, ‖lap^[n] (dirichletHeat z r a f t) y‖ ≤ M := by
    intro y hy
    exact (((hk n).2 t ht).2.2.1 y (subset_closure hy)).trans
      (ENNReal.toReal_le_of_le_ofReal hM (load_bound ho hs' (fun w _ => hu w)))
  have he := ((point d hd γ hg j ν z r a hr ha G hG h hh f hf).1 x hx).2
  rw [Pi.sub_apply] at he
  rw [he]
  have hl := smooth_lap hf.1
  exact sum_bound ha hh
    (killed_bound (mul_nonneg hN hA) (bound _ hl hA (fun y _ => h1 y)) h x)
    (bound _ (smooth_lap (hs h hh.le)) hA (hb 1 hA h1 hl h hh.le) x hx)
    (fun s ht => killed_bound (mul_nonneg hN hD)
      (bound _ (smooth_lap (smooth_lap (hs _ (sub_nonneg.mpr ht.2)))) hD
        (hb 2 hD h2 (smooth_lap hl) _ (sub_nonneg.mpr ht.2))) s x)

end

end SpontaneousStochasticity.Deductions.Intervals
