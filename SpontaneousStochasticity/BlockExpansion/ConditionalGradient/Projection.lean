module

public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Interior

/-! # Projection of the conditional flux and the improved local estimate -/

@[expose] public section
noncomputable section

namespace SpontaneousStochasticity.BlockExpansion.ConditionalGradient

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP) {β C E K N : ℝ} {ζ : Vec d → ℝ}
  {w : ShellSequence d → Vec d → ℝ} {g F : ShellSequence d → Vec d → Vec d}
  {M D : ShellSequence d → ℝ}

def projectedConst (d : ℕ) (C E K N : ℝ) := K * (jConst d C E + N)

def total (d : ℕ) (C E K N : ℝ) :=
  max (max N (jConst d C E))
    (max (projectedConst d C E K N) (yConst C E (projectedConst d C E K N)))

lemma enlarge {X : Type*} [TopologicalSpace X] [ContinuousENorm X] {p a c : ℝ}
    {f : ShellSequence d → X} (hg : 0 < γ) (hac : a ≤ c)
    (h : Moment P p (a * γ * Real.sqrt b.h) f) :
    Moment P p (c * γ * Real.sqrt b.h) f :=
  raise h (by gcongr)

def Result (β B : ℝ) (ζ : Vec d → ℝ) (w : ShellSequence d → Vec d → ℝ)
    (g F : ShellSequence d → Vec d → Vec d) : Prop :=
  Integrable (b.newFlux ζ b.du) P.toMeasure ∧ Integrable b.quadratic P.toMeasure ∧
  P.toMeasure[b.newFlux ζ b.du | old d b.m] =ᵐ[P.toMeasure] 0 ∧
  P.toMeasure[b.quadratic | old d b.m] =ᵐ[P.toMeasure] (fun _ => ∫ ω, b.quadratic ω ∂P.toMeasure) ∧
  Integrable (b.J ζ b.dw) P.toMeasure ∧
  P.toMeasure[b.J ζ b.dw | old d b.m] =ᵐ[P.toMeasure] b.J ζ g ∧
  Moment P 8 B (T b ζ) ∧ Moment P 6 B (b.J ζ g) ∧
  NegProjection P (fun ω => smooth ζ b.m (g ω) 0)
    (fun ω => b.J ζ g ω + orientation b.adj • (P.toMeasure[T b ζ | old d b.m] ω)) ∧
  (∀ x, Moment P 6 B (fun ω => smooth ζ b.m (g ω) x)) ∧
  Moment P 4 B (b.Y β 1 w g F)

/-- Proposition 5.1, Step 4, for one admissible block. The projection removes
the constant quadratic flux before the sixth moment estimate is applied. -/
lemma fixed (hs : stationaryGradientsStmt) (hr : stationaryRieszStmt) (hd : 2 ≤ d)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hb : β ≤ 1) (hζ : IsKernel ζ)
    (hc : 0 < C) (he : 0 < E) (hk : 0 < K) (hn : 0 < N)
    (hR : ∀ L : ShellGradientL2 P, MemLp (⇑L) (ENNReal.ofReal 6) P.toMeasure →
      eLpNorm (⇑(Compare.comparisonProjection P L)) (ENNReal.ofReal 6) P.toMeasure ≤
        ENNReal.ofReal K * eLpNorm (⇑L) (ENNReal.ofReal 6) P.toMeasure)
    (hp : NegProjection P (fun ω => smooth ζ b.m (b.dw ω) 0)
      (fun ω => b.J ζ b.dw ω + orientation b.adj • b.newFlux ζ b.dv ω))
    (hq : @AEStronglyMeasurable _ _ _ (fresh b) _ (⇑b.q) P.toMeasure)
    (ht : Moment P 8 (N * γ * Real.sqrt b.h) (T b ζ))
    (hw : b.MeanPair w g F) (hl : LocalData b ζ β C E w g F M D) :
    Result b β (total d C E K N * γ * Real.sqrt b.h) ζ w g F := by
  obtain ⟨G,hG,rfl⟩ := hw.2.2.2.2
  obtain ⟨hi,hj⟩ := J_cond b hζ hG
  obtain ⟨hu,hu'⟩ := new_cond b hζ hs
  obtain ⟨hq₁,hq₂⟩ := quadratic_cond b hq
  obtain ⟨ha,ha'⟩ := new_add b hζ
  have hy := split_cond (orientation b.adj) hi hu ha hq₁ ha' hj hu' hq₂
  have hproj := project_cond hP hr hd b.m
    (orientation b.adj • (∫ ω, b.quadratic ω ∂P.toMeasure)) hp (smooth_cond b hζ hG)
    (Y' := fun ω => b.J ζ (fun ω x => (shellRealization G ω x).toVec) ω +
      orientation b.adj • (P.toMeasure[T b ζ | old d b.m] ω)) hy
  have hjm := flux_moment b hg hg' hc he hl
    (integrable_condExp.aestronglyMeasurable.congr hj)
  have hjp := jPos d hc he
  have hor : |orientation b.adj| = 1 := by unfold orientation; split <;> norm_num
  have hsm : Moment P 6 (projectedConst d C E K N * γ * Real.sqrt b.h)
      (fun ω => sm ζ b.m G ω 0) := by
    refine raise (projected hk hR hor (by positivity) (by positivity) hjm ht hproj) ?_
    unfold projectedConst
    exact le_of_eq (by ring)
  obtain ⟨hall,hsp⟩ := sm_moments hP hζ b.m G hsm
  have hpos : 0 < projectedConst d C E K N := mul_pos hk (add_pos hjp hn)
  have hY := interior_moment b hg hc he hpos hb hl hw hsp
  refine ⟨hu,hq₁,hu',hq₂,hi,hj,enlarge b hg ?_ ht,enlarge b hg ?_ hjm,hproj,
    fun x => enlarge b hg ?_ (hall x), enlarge b hg ?_ hY⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma full_width (hg : 0 < γ) (hg' : γ ≤ 1) : (b.h : ℝ) ≤ γ⁻¹ := by
  apply b.upper.trans
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le hg (Real.le_sqrt_of_sq_le (by nlinarith))

lemma local_data {v : ShellSequence d → Vec d → ℝ}
    {l L : ShellSequence d → Vec d → Vec d}
    (hw : b.MeanPair w g F) (hv : b.MeanPair v l L)
    (hs : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (v ω) (l ω) (L ω))
    (hr : Moment P 8 (E * Real.sqrt γ) (rough b β v l))
    (hf : Moment P 12 (E * γ * Real.sqrt b.h) (load b β L))
    (hp : ∀ ω, 1 ≤ M ω ∧ 0 ≤ D ω)
    (hm : Moment P 64 C M) (hd : Moment P 24 (kConst C * Real.sqrt γ) D)
    (hb : ∀ᵐ ω ∂P.toMeasure, ∀ adj : Bool,
      LocalBounds ζ b.m β b.ν b.s C (M ω) (D ω) 0 (coeff b.ν b.m adj ω)) :
    LocalData b ζ β C E w g F M D := by
  obtain ⟨hy,hl⟩ := transferred_sizes b hw hv β
  exact ⟨transferred_solution b hw hv hs, (eLpNorm_congr_ae hy).ge.trans hr,
    (eLpNorm_congr_ae hl).ge.trans hf, hp, hm, hd, hb.mono fun _ h => h b.adj⟩

end SpontaneousStochasticity.BlockExpansion.ConditionalGradient
