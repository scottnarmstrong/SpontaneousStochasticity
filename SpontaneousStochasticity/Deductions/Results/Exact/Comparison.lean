module

public import SpontaneousStochasticity.Deductions.Results.FixedTime
import SpontaneousStochasticity.PathResults.Prescribed.Barrier
import SpontaneousStochasticity.PathResults.Prescribed.Comparison
import SpontaneousStochasticity.PathResults.Prescribed.Cutoff
import SpontaneousStochasticity.PathResults.Prescribed.Green
import SpontaneousStochasticity.Localexit.Bump
import SpontaneousStochasticity.Localexit.ComparisonTail
import SpontaneousStochasticity.Localexit.Diffusivity
import SpontaneousStochasticity.Gauss.Asymptotics

/-! # Prescribed crossings and comparison chains with shared constants -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Homogenization MeasureTheory MarkovProcess Set Localexit Viscous Gauss Filter
open PathResults PathResults.Prescribed
open scoped ENNReal NNReal Topology

private theorem target_step (green : greenOperatorStmt) (heat : dirichletHeatStmt)
    (point : pointwiseComparisonStmt) (d : ℕ) (hd : 2 ≤ d) :
    ∃ p δ : ℝ, p ∈ Ioo (0 : ℝ) 1 ∧ 0 < δ ∧
      ∀ {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
        (y : Vec d) (a : ℝ), 0 < a →
      ∀ G, greenDifference (openCube y 1) ν a (anchoredStream hg j) G →
        greenNorm (openCube y 1) G ≤ ENNReal.ofReal (δ / a) →
      ∀ (z x : Vec d), euclideanDist y z ≤ 1/8 → euclideanDist x y ≤ 1/32 →
      ∀ h : ℝ, 0 < h → a*h ∈ Icc (1/2 : ℝ) 4 →
        ENNReal.ofReal p ≤ (livePathLawFor hd hg j ν x).toMeasure
          {w | euclideanDist (w h.toNNReal) z ≤ 1/32 ∧
            (h.toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (openCube y 1) w} := by
  obtain ⟨b, hb, hlow⟩ := heat_lower heat d hd
  obtain ⟨M, hM, hcut⟩ := cutoff d
  let p := min (b/2) (1/2)
  have hp : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hb) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  let δ := p / (6*M)
  have hδ : 0 < δ := div_pos hp.1 (by positivity)
  refine ⟨p, δ, hp, hδ, ?_⟩
  intro γ hg j ν y a ha G hG hn z x hz hx h hh hah
  obtain ⟨f, hf, h0, h1, hbnd, hz0, hL, hLL⟩ := hcut y z hz
  have hxQ : x ∈ openCube y 1 := goodCubeBall_subset_openCube y hx
  have hxz : euclideanDist x z ≤ 5/32 := by
    have htri : euclideanDist x z ≤ euclideanDist x y + euclideanDist y z := by
      simp only [euclideanDist_eq_norm_sub_ofVec, ← dist_eq_norm]
      exact dist_triangle _ _ _
    linarith
  have hheat := hlow y z hz f hf h0 h1 (a*h) hah x hxQ hxz
  have heq : PathResults.dirichletHeat y 1 (a*h) f 1 x = PathResults.dirichletHeat y 1 a f h x := by
    simp only [PathResults.dirichletHeat, mul_one]
  rw [heq] at hheat
  have herr := pointwise_error green heat point hd hg j ν ha hG hδ.le hn hh hah.2
    hf hM hL hLL hxQ
  rw [show 6 * δ * M = p by unfold δ; field_simp] at herr
  let L := livePathLawFor hd hg j ν
  let F := PathResults.dirichletHeat y 1 a f h x
  let P := killedAt (openCube y 1) L h f x
  have hF : b ≤ ‖F‖ := hheat.trans (Complex.re_le_norm _)
  have hP : p ≤ ‖P‖ := by
    have hdiff : ‖F‖ - ‖P‖ ≤ p :=
      (norm_sub_norm_le F P).trans ((norm_sub_rev F P).le.trans herr)
    linarith only [hF, hdiff, show p ≤ b/2 from min_le_left _ _]
  exact (ENNReal.ofReal_le_ofReal hP).trans (killed_le_event hbnd hz0 h x)

private theorem small_disorder (C ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1/32 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
      C * Real.sqrt γ * gaussianLogScale γ ^ (7/2 : ℝ) ≤ ε := by
  apply gaussian_exists_gamma_threshold
  have ht := (gaussian_rpow_logScale_tendsto_zero (a := 1/2) (b := 7/2)
    (by norm_num) (by norm_num)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with γ hγ
  rw [Real.sqrt_eq_rpow, mul_assoc]
  exact le_of_lt hγ

private theorem time_range {a D s : ℝ} (hD : 0 < D) (ha : D/2 ≤ a ∧ a ≤ 2*D)
    (hs : s ∈ Icc (1 : ℝ) 2) : a * (s / D) ∈ Icc (1/2 : ℝ) 4 := by
  have hs' : 0 < s := zero_lt_one.trans_le hs.1
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hD).mpr (by
    linarith only [mul_le_mul_of_nonneg_right ha.1 hs'.le,
      mul_le_mul_of_nonneg_left hs.1 hD.le]),
    (div_le_iff₀ hD).mpr (by
      linarith only [mul_le_mul_of_nonneg_right ha.2 hs'.le,
        mul_le_mul_of_nonneg_left hs.2 hD.le])⟩

/-- Lemmas 9.5 and 9.6. One choice of comparison-event constants gives the prescribed-time crossing
bound, the low-shell complement estimate, and for every tolerance the exponential lower bound for
chains of every length and every positive viscosity. -/
theorem comparisonChain (d : ℕ) (hd : 2 ≤ d) :
    ∃ p₀ : ℝ, p₀ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ cstar : ℝ, 0 < cstar →
        ∃ (g : Ioc (0 : ℝ) (1/32)) (reg inj ε₀ c C : ℝ),
          0 < reg ∧ 0 < inj ∧ ε₀ ∈ Ioc (0 : ℝ) (1/4) ∧ 0 < c ∧ 0 < C ∧
          (∀ (γ : ℝ), 0 < γ ∧ γ ≤ g.1 →
            ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
            ∀ (ν : Ioi (0 : ℝ)) (y : Vec d) (ε : ℝ),
              C * Real.sqrt γ * gaussianLogScale γ ^ (7/2 : ℝ) ≤ ε → ε ≤ 1/4 →
              P.toMeasure (localexitLowShellEvent
                (CoarseObservables.cutoffABKModel P hP ν) reg y ε)ᶜ ≤
                ENNReal.ofReal (Real.exp (-(c * ε^2 * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ))))) ∧
          (∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1)
            (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
            let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
            let D := Real.sqrt (cstar / γ)
            ∀ ν : Ioi (0 : ℝ), ν.1 ≤ D → ∀ y e : Vec d, euclideanNorm e = 1 →
              ∀ j : OmegaReg d γ, j.1 ∈ localexitComparisonEvent hP ν reg inj y ε₀ →
                ∀ x : Vec d, euclideanDist x y ≤ 1/32 → ∀ s ∈ Icc (1 : ℝ) 2,
                  let h := (s / D).toNNReal
                  ENNReal.ofReal p₀ ≤ (livePathLawFor hd hg j ν x).toMeasure
                    {w | euclideanDist (w h) (y + (1/8 : ℝ) • e) ≤ 1/32 ∧
                      (h : ℝ≥0∞) < ContinuousPath.exitTime (openCube y 1) w}) ∧
          ∀ ε ∈ Ioc (0 : ℝ) (1/4), ∃ g₁ : Ioc (0 : ℝ) (1/32),
            ∀ (γ : ℝ), 0 < γ ∧ γ ≤ g₁.1 →
              ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
                (ν : Ioi (0 : ℝ)) (e : Vec d), euclideanNorm e = 1 → ∀ N : ℕ,
                  ENNReal.ofReal (Real.exp (-(N : ℝ))) ≤ P.toMeasure
                    (⋂ i < N, localexitComparisonEvent hP ν reg inj (Chain.chainCenter e i) ε) := by
  obtain ⟨p, δ, hp, hδ, hstep⟩ := target_step greenOperator dirichletHeat pointwiseHeat d hd
  refine ⟨p, hp, ?_⟩
  intro cstar hc
  obtain ⟨gT, c, C, reg, hgT, hc', hC, hreg, htail⟩ := localexitLowShellEvent_tail d cstar hc
  obtain ⟨gG, inj, A, hgG, hinj, hA, hgreen⟩ := event_green greenOperator d hd cstar hc reg hreg
  obtain ⟨gD, hgD, h32, hsig⟩ := localexit_effectiveDiffusivity_bounds d cstar hc
  let ε₀ := min (1/4) (δ/A)
  have hε₀ : ε₀ ∈ Ioc (0 : ℝ) (1/4) :=
    ⟨lt_min (by norm_num) (div_pos hδ hA), min_le_left _ _⟩
  have hAε : A * ε₀ ≤ δ := by rw [mul_comm, ← le_div_iff₀ hA]; exact min_le_right _ _
  let g : Ioc (0 : ℝ) (1/32) :=
    ⟨min (min gT gG) gD, lt_min (lt_min hgT hgG) hgD, (min_le_right _ _).trans h32⟩
  have hT : g.1 ≤ gT := (min_le_left _ _).trans (min_le_left _ _)
  have hG : g.1 ≤ gG := (min_le_left _ _).trans (min_le_right _ _)
  have hD : g.1 ≤ gD := min_le_right _ _
  refine ⟨g, reg, inj, ε₀, c, C, hreg, hinj, hε₀, hc', hC, ?_, ?_, ?_⟩
  · intro γ hγ P hP ν y ε hlo hhi
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure _)]
    exact ENNReal.ofReal_le_ofReal (htail hP (hγ.2.trans hT) ν y ε hlo hhi)
  · intro γ hγ P hP hg D ν hν y e he j hj x hx s hs
    have hDpos : 0 < D := Real.sqrt_pos.mpr (div_pos hc hγ.1)
    have hσ := hsig hγ.1 (hγ.2.trans hD) hP ν hν
    let a := (effectiveDiffusivity P hP 0 ν : ℝ)
    have ha : 0 < a := (effectiveDiffusivity P hP 0 ν).2
    obtain ⟨G, hG', hn⟩ := hgreen hP hg (hγ.2.trans hG) ν ε₀ hε₀ j y hj
    have hz : euclideanDist y (y + (1/8 : ℝ) • e) ≤ 1/8 := by
      unfold euclideanDist
      rw [show y - (y + (1/8 : ℝ) • e) = -((1/8 : ℝ) • e) by abel,
        euclideanNorm_neg, euclideanNorm_smul, he]
      norm_num
    exact hstep hg j ν y a ha G hG'
      (hn.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hAε ha.le)))
      _ x hz hx (s/D) (div_pos (zero_lt_one.trans_le hs.1) hDpos) (time_range hDpos hσ hs)
  · intro ε hε
    obtain ⟨g₁, hprefix⟩ := prefixProbability d hd cstar hc reg inj ε c hreg hinj hε hc'
    obtain ⟨gS, hgS, hS32, hsmall⟩ := small_disorder C ε hε.1
    let g' : Ioc (0 : ℝ) (1/32) :=
      ⟨min (min g.1 g₁.1) gS, lt_min (lt_min g.2.1 g₁.2.1) hgS,
        (min_le_right _ _).trans hS32⟩
    refine ⟨g', ?_⟩
    intro γ hγ P hP ν e he N
    have hγg : γ ≤ g.1 := hγ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hγ₁ : γ ≤ g₁.1 := hγ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hγS : γ ≤ gS := hγ.2.trans (min_le_right _ _)
    refine hprefix γ ⟨hγ.1, hγ₁⟩ P hP ν (fun y => ?_) e he N
    rw [← ofReal_measureReal (measure_ne_top P.toMeasure _)]
    exact ENNReal.ofReal_le_ofReal
      (htail hP (hγg.trans hT) ν y ε (hsmall γ hγ.1 hγS) hε.2)

end SpontaneousStochasticity.Deductions.Results
