module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Expansion
import SpontaneousStochasticity.Deductions.Mollified.FluxError
import SpontaneousStochasticity.Deductions.Mollified.Projection
import SpontaneousStochasticity.BlockExpansion.Smoothed.Inputs
import SpontaneousStochasticity.BlockExpansion.Smoothed.Top
import SpontaneousStochasticity.BlockExpansion.Smoothed.Smooth
import SpontaneousStochasticity.BlockExpansion.Smoothed.Moments
import SpontaneousStochasticity.BlockExpansion.Smoothed.Measurable
import SpontaneousStochasticity.BlockExpansion.Smoothed.Spatial
import SpontaneousStochasticity.BlockExpansion.Smoothed.Products
import SpontaneousStochasticity.CutoffRegularity.Regularity
import SpontaneousStochasticity.BlockExpansion.Smoothed.Mollified
import SpontaneousStochasticity.BlockExpansion.Smoothed.Projection
import SpontaneousStochasticity.BlockExpansion.Smoothed.Difference
import SpontaneousStochasticity.BlockExpansion.Smoothed.Size
import SpontaneousStochasticity.BlockExpansion.Smoothed.Equation

/-! # Mollified stationary gradients and the difference across a block -/

public section

namespace SpontaneousStochasticity.Deductions.Mollified

open MeasureTheory Homogenization BlockExpansion BlockExpansion.Smoothed Interfaces.Common
open scoped ENNReal

/-- Lemma 4.15. Mollifying the stationary gradient at its cutoff gives
an order 24 estimate for the deviation from the prescribed slope. -/
theorem mollifiedGradient (stat : stationaryGradientsStmt) (riesz : stationaryRieszStmt)
    (loc : localEstimatesStmt) : mollifiedGradientStmt := by
  intro d c hc hd ζ hζ
  let : NeZero d := ⟨by omega⟩
  obtain ⟨k, A, R, H⟩ := CutoffRegularity.cutoff_regularity d c hc
  have hR : isCutoffPairingRegularityConstant d c R := ⟨k, A, H⟩
  obtain ⟨C,t,hC,ht,h32,_,Hloc⟩ := loc d c hc hd R hR ζ hζ
  obtain ⟨L,hL,hQ⟩ := riesz_bound riesz d hd
  obtain ⟨K,t',hK,ht',Htop⟩ := top_energy stat d c hc
  refine ⟨L * (C * (C * 96 ^ 2 * K)), min t t', by positivity, lt_min ht ht',
    (min_le_left _ _).trans h32, ?_⟩
  intro γ hγ hsmall P hP m ν adj e he x
  obtain ⟨M,D,_,_,_,_,hD,hl⟩ := Hloc γ hγ (le_min_iff.mp hsmall).1 P hP m ν 0
  have top := Htop γ hγ (le_min_iff.mp hsmall).2 P hP ν m
  let s := effectiveDiffusivity P hP m ν
  let g := gradient hP ν m adj e
  have hE : Moment P 32 K (fun ω => energy ν s (cube 0 (m+1)) (g ω)) := by
    unfold Moment
    rw [eLpNorm_congr_ae (energy_eq hP ν s e 0 (m+1) (correction hP ν m adj e))]
    exact ofReal_moment (weaken (top (m+1) (by omega) adj e he) (by norm_num) le_rfl)
  have hJ := unloaded_moment stat hP ν m adj e hζ (B := C * 96 ^ 2 * Real.sqrt γ)
    hC.le (by positivity)
    (hl.mono fun _ h => h adj) (hD 96 (by norm_num)) hE (ae_of_all _ fun _ => le_rfl)
  have hp := project_mollified stat hP ν m m adj e hζ s.2 (mem_two_of_moment24 hJ)
  have hX := project_bound hp hJ hL.le (hQ γ c P hP)
  rw [show L * (C * (C * 96 ^ 2 * Real.sqrt γ * K)) =
    L * (C * (C * 96 ^ 2 * K)) * Real.sqrt γ by ring] at hX
  exact transport hζ hP m g (grad_shift hP ν m adj e) _ hX x

/-- Proposition 5.1, Step 1. Adding shells produces a loaded difference
whose mollified gradient has order 24 and whose local size has order 16.
The two bounds grow as the square root of the block width. -/
theorem projectedDifference (stat : stationaryGradientsStmt) (riesz : stationaryRieszStmt)
    (loc : localEstimatesStmt) (shell : shellMomentsStmt) (below : belowCutoffStmt)
    (skew : smoothSkewStmt) : projectedDifferenceStmt := by
  intro d c hc hd
  let : NeZero d := ⟨by omega⟩
  intro R hR ζ hζ
  obtain ⟨C,t,hC,ht,h32,hcap,Hloc⟩ := loc d c hc hd R hR ζ hζ
  obtain ⟨A,U,u,hA,hU,hu,Hin⟩ := inputs shell below d c hc hd R hR
  obtain ⟨K,hK,Hpoint⟩ := pointwise stat skew d hd ζ hζ
  obtain ⟨Q,hQ,HQ⟩ := riesz_bound riesz d hd
  let B := C * 384 ^ 2
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨L,J,hL,hJ,Hsource⟩ := source_moments d hA hB hC hK hU
  let G := Q * J
  let Y := C * (G + B*A + L)
  let W := max L (max G Y)
  let τ := min t u
  have hτ : τ ≤ t := min_le_left _ _
  have hr : 0 ≤ R := by
    obtain ⟨_,_,_,_,_,h,_⟩ := hR
    exact zero_le_one.trans h
  have hsmall : R * Real.sqrt τ ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hτ) hr).trans hcap
  refine ⟨W,τ,hL.trans_le (le_max_left _ _),lt_min ht hu,
    hτ.trans h32,hsmall,?_⟩
  intro γ hγ hgt P hP b
  let a := Real.sqrt γ
  let r := Real.sqrt (γ * b.h)
  let β := R * a
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have har : a ≤ r := scale_order b hγ
  have ha1 : a ≤ 1 := Real.sqrt_le_one.mpr ((hgt.trans hτ).trans (h32.trans (by norm_num)))
  have hb : 0 ≤ β := mul_nonneg hr ha
  have hb' : β ≤ 1/4 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgt) hr).trans hsmall
  obtain ⟨hZ,hH,hS⟩ := Hin γ hγ (le_min_iff.mp hgt).2 P hP b
  obtain ⟨M,D,_,_,hpos,hM,hD,hl⟩ := Hloc γ hγ (hgt.trans hτ) P hP b.m b.ν 0
  have hd' : Moment P 384 (B*a) D := hD 384 (by norm_num)
  have hp := Hpoint b β C M D hγ hb hb' hC (fun ω => (hpos ω).2)
    (hl.mono fun _ h => h b.adj) (finite hZ (by norm_num)) (finite hH (by norm_num))
  obtain ⟨hF,hJ'⟩ := Hsource b β ζ D a r ha ha1 har hZ hd' hH hS
    (load_measurable b β 5).aestronglyMeasurable (aestronglyMeasurable_source b stat hγ hζ)
    (hp.mono fun _ h => h.2.1)
  have hEd : ∀ᵐ ω ∂P.toMeasure,
      energy b.ν b.s (cube 0 (b.m+1)) (b.du ω) ≤ ENNReal.ofReal (ratio d) * initial b β ω := by
    refine ae_of_all _ fun ω => (energy_small b.m b.ν b.s (b.du ω)).trans ?_
    apply mul_le_mul' le_rfl
    unfold initial Expansion.Y localSize
    exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_left zero_le)
  have hOld := unloaded_moment stat hP b.ν b.m b.adj b.e hζ
    (B := C * 96 ^ 2 * Real.sqrt γ) hC.le (by positivity) (hl.mono fun _ h => h b.adj) (hD 96 (by norm_num))
    (scaled hZ (ratio_pos d).le) hEd
  have hproj := project_difference b stat hγ hζ hJ' hOld
  have hm := project_bound hproj hJ' hQ.le (HQ γ c P hP)
  rw [← mul_assoc Q] at hm
  obtain ⟨hX,havg⟩ := translate_average b hζ hm
  have hY := size_moment b β ζ M D hA hB hC hL (mul_pos hQ hJ) ha har
    hZ hd' hM hF havg (size_measurable b β 3) (hp.mono fun _ h => h.2.2)
  have hLW : L ≤ W := le_max_left _ _
  have hGW : G ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hYW : Y ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hp.mono fun _ h => h.1, weaken hF le_rfl (mul_le_mul_of_nonneg_right hLW ha),
    hproj, fun x => weaken (hX x) le_rfl (mul_le_mul_of_nonneg_right hGW (ha.trans har)),
    weaken hY le_rfl (mul_le_mul_of_nonneg_right hYW (ha.trans har))⟩

end SpontaneousStochasticity.Deductions.Mollified
