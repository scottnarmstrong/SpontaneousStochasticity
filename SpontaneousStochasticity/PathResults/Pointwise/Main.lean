module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.PathResults.Pointwise.Identity
import SpontaneousStochasticity.PathResults.Pointwise.Green
import SpontaneousStochasticity.PathResults.Pointwise.Projection
import SpontaneousStochasticity.Sharp.Green.Curves
import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Pointwise comparison of the killed diffusion and Dirichlet heat semigroups -/

open Homogenization MeasureTheory MarkovProcess Set
open scoped ENNReal

namespace SpontaneousStochasticity.PathResults.Pointwise
open Viscous Sharp.Green
public section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {r a h : ℝ} {f : Wave d} {G : Wave d → Wave d}

private theorem contraction {C : ℝ} (hc : 0 ≤ C) (hf : ∀ y ∈ Q, ‖f y‖ ≤ C)
    (s : ℝ) (x : Vec d) : ‖killedAt Q L s f x‖ ≤ C := by
  let A := {w : ContinuousPath (Vec d) | ENNReal.ofReal s < ContinuousPath.exitTime Q w}
  refine (norm_setIntegral_le_of_norm_le_const (μ := (L x).toMeasure)
    (C := C) (s := A) (f := fun w => f (w s.toNNReal)) (measure_lt_top _ _) ?_).trans ?_
  · intro w hw
    exact hf _ (ContinuousPath.mem_of_lt_exitTime Q w s.toNNReal hw)
  exact mul_le_of_le_one_right hc (by
    unfold Measure.real
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by rw [ENNReal.ofReal_one]; exact prob_le_one))

private theorem sum_bound {N A D : ℝ} {u v : ℂ} {w : ℝ → ℂ}
    (ha : 0 < a) (hh : 0 < h) (hu : ‖u‖ ≤ N * A) (hv : ‖v‖ ≤ N * A)
    (hw : ∀ s ∈ Ioc 0 h, ‖w s‖ ≤ N * D) :
    ‖(a : ℂ) * u - (a : ℂ) * v + (a : ℂ)^2 * ∫ s in Ioc 0 h, w s‖ ≤
      N * (2*a * A + h*a^2 * D) := by
  have hi : ‖∫ s in Ioc 0 h, w s‖ ≤ N * D * h := by
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hw).trans ?_
    simp [Measure.real, Real.volume_Ioc, hh.le]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc
    _ ≤ a * (N * A) + a * (N * A) + a^2 * (N * D * h) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu ha.le)
        (mul_le_mul_of_nonneg_left hv ha.le)) (mul_le_mul_of_nonneg_left hi (sq_nonneg _))
    _ = _ := by ring

private theorem comparison_bound [NeZero d] (hop : greenOperatorStmt) (heat : dirichletHeatStmt)
    (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G)
    (hh : 0 < h) (hf : smoothTest (openCube z r) f) (hx : x ∈ openCube z r) :
    let U := openCube z r
    let normQ := fun v : Wave d => (eLpNorm v ∞ (volume.restrict U)).toReal
    ‖killedAt U L h f x - dirichletHeat z r a f h x‖ ≤
      (greenNorm U G).toReal * (2*a * normQ (lap f) + h*a^2 * normQ (lap (lap f))) := by
  let F := dirichletHeat z r a f
  let Q := openCube z r
  let normQ := fun v : Wave d => (eLpNorm v ∞ (volume.restrict Q)).toReal
  have hQ := (viscousCube_domain z r).1
  obtain ⟨h0, _, _, _, _, hi⟩ := heat d hd z r a hr ha f hf
  have hm (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      MemLp (lap^[n] (F s)) ∞ (volume.restrict Q) := by
    apply mem_cube hQ (compact_cube z r)
    exact (hi n).1.comp (f := fun y => (s,y)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hy => ⟨hs, hy⟩)
  have hb (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (y) (hy : y ∈ Q) :
      ‖G (lap^[n] (F s)) y‖ ≤ (greenNorm Q G).toReal * normQ (lap^[n] f) :=
    green_bound hop hd hr ha hG (hm n s hs) ENNReal.toReal_nonneg
      (fun w hw => ((hi n).2 s hs).2.2.1 w (subset_closure hw)) hy
  have he : G (lap (F 0)) = G (lap f) :=
    green_congr hop hd hr ha hG (hm 1 0 le_rfl) (lap_eqOn hQ (h0.mono subset_closure))
  have hb0 (y) (hy : y ∈ Q) : ‖G (lap f) y‖ ≤ (greenNorm Q G).toReal * normQ (lap f) := by
    rw [← he]
    exact hb 1 0 le_rfl y hy
  dsimp only
  rw [(pointwise_identity hop heat hd hL hr ha hG hh hf hx).2]
  have hn (v : Wave d) : 0 ≤ (greenNorm Q G).toReal * normQ v :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact sum_bound ha hh (contraction (hn _) hb0 h x) (hb 1 h hh.le x hx)
    (fun s hs => contraction (hn _) (hb 2 (h-s) (sub_nonneg.mpr hs.2)) s x)

/-- Lemma 9.1. The killed semigroup differs from Dirichlet heat by two
endpoint terms and a time integral of the Green difference. Its supremum
error is bounded by the full Green operator norm times the two heat loads. -/
theorem pointwiseComparison (hop : greenOperatorStmt) (heat : dirichletHeatStmt) :
    pointwiseComparisonStmt := by
  intro d hd γ hg j ν z r a hr ha Q G hG h hh f hf
  let : NeZero d := ⟨by omega⟩
  let L := livePathLawFor hd hg j ν
  let D := killedAt Q L h f - dirichletHeat z r a f h
  let normQ := fun v : Wave d => (eLpNorm v ∞ (volume.restrict Q)).toReal
  let C := 2*a * normQ (lap f) + h*a^2 * normQ (lap (lap f))
  have hL := livePathLawFor_isViscousPathFamily hd hg j ν
  have hQ := (viscousCube_domain z r).1
  refine ⟨fun _ hx => pointwise_identity hop heat hd hL hr ha hG hh hf hx, ?_⟩
  have hm : Measurable D :=
    (killed_measurable hL hQ hf.1.continuous.measurable h).sub
      ((heat d hd z r a hr ha f hf).2.2.1 h hh.le).continuous.measurable
  have hb : ∀ᵐ y ∂volume.restrict Q, ‖D y‖ ≤ (greenNorm Q G).toReal * C :=
    (ae_restrict_mem hQ.measurableSet).mono fun _ hy =>
      comparison_bound hop heat hd hL hr ha hG hh hf hy
  refine ⟨memLp_top_of_bound hm.aestronglyMeasurable _ hb, ?_⟩
  have hfin := (green_properties hop hd hr ha hG).1
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound hb).trans ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]

end
end SpontaneousStochasticity.PathResults.Pointwise
