module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.PathResults.StoppedLimit.Potentials
import SpontaneousStochasticity.PathResults.StoppedLimit.Stability
import SpontaneousStochasticity.Stopped.Terminal
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.UrysohnsLemma
import SpontaneousStochasticity.Stopped.Occupation

/-! # Fixed-start recovery of smooth occupations in Proposition 2.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open SpontaneousStochasticity.PathResults PathResults.StoppedLimit
open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ}

local notation "Path" => ContinuousPath (Vec d)

open ContinuousPath Viscous

variable {μ : PathLaw d} {x : Vec d} {Q : Opens (Vec d)} {a : ℝ}

/-- The initial marginal of the limit is the point mass at the limiting start. -/
private theorem fixed_start {ν : ℕ → PathLaw d} (hν : Tendsto ν atTop (𝓝 μ))
    (h : ∀ k, (ν k).toMeasure {w | w 0 = x} = 1) :
    μ.toMeasure {w | w 0 = x} = 1 := by
  let e := ContinuousPath.eval (alpha := Vec d) 0
  have he : Continuous e := ContinuousPath.continuous_eval 0
  have hmap (k : ℕ) : (ν k).map e = diracProba (x) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (ν k).toMeasure.map e = Measure.dirac (x)
    rw [Measure.map_congr (show e =ᵐ[(ν k).toMeasure] (fun _ => x) from start_ae (h k)),
      Measure.map_const, measure_univ, one_smul]
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hν he
  have hm : μ.map e = diracProba x :=
    tendsto_nhds_unique (hl.congr hmap) tendsto_const_nhds
  change μ.toMeasure (e ⁻¹' {x}) = 1
  rw [← ProbabilityMeasure.map_apply' _ he.measurable.aemeasurable (measurableSet_singleton x), hm]
  exact diracProba_toMeasure_apply_of_mem (mem_singleton x)

/-- Evaluation at zero and the terminal conditional expectation identify
the occupation even if the limiting start lies on the boundary. -/
private theorem recover (hstart : μ.toMeasure {w | w 0 = x} = 1)
    (ha : 0 < a) {u f : C(Vec d, ℝ)} (hz : ∀ y ∉ Q, u y = 0)
    {b c : ℝ} (hu : ∀ y, ‖u y‖ ≤ b) (hf : ∀ y, ‖f y‖ ≤ c)
    (hm : Martingale (stoppedPotentialProcess Q a u f) canonicalFiltration μ.toMeasure) :
    u x = ∫ w, occupationIntegral (Q : Set (Vec d)) a (⇑f) w ∂μ.toMeasure := by
  have he := (Stopped.stopped_martingale_terminal ha hz ((norm_nonneg _).trans (hu 0))
    ((norm_nonneg _).trans (hf 0)) hu hf μ hm).2.2 0
  have hzero : (fun _ => u x) =ᵐ[μ.toMeasure] stoppedPotentialProcess Q a u f 0 := by
    filter_upwards [start_ae hstart] with w hw
    have ht : exitTimeTrunc Q 0 w = 0 := le_zero_iff.mp (exitTimeTrunc_le _ _ _)
    simp [stoppedPotentialProcess, ht, hw]
  calc
    _ = ∫ _ : Path, u x ∂μ.toMeasure := by simp
    _ = _ := (integral_congr_ae (hzero.trans he)).trans (integral_condExp (canonicalFiltration.le 0))

/-- Lemma 7.5(iii) on a single cube, assuming convergence only from the given start. -/
theorem smooth_recovery (hocc : occupationMartingaleStmt) (hd : 2 ≤ d)
    {V : ℕ → Family d} (hV : ∀ n, markovFamily (V n))
    (hν : Tendsto (fun n => V n x) atTop (𝓝 μ))
    (hc : ∃ (z : Vec d) (r : ℝ), 0 < r ∧ (Q : Set (Vec d)) = openCube z r)
    (ha : 0 < a) (f : 𝓓(Q, ℝ)) (u : C(Vec d, ℝ)) (v : ℕ → C(Vec d, ℝ))
    (hz : ∀ y ∉ Q, u y = 0) {b : ℝ} (hu : ∀ y, ‖u y‖ ≤ b)
    (he : ∀ n, ⇑(v n) = occupation (V n) Q a f)
    (hv : ∀ n y, ‖v n y‖ ≤ b) (hlim : TendstoUniformly (fun n => ⇑(v n)) (⇑u) atTop) :
    u x = ∫ w, occupationIntegral (Q : Set (Vec d)) a (⇑f) w ∂μ.toMeasure := by
  obtain ⟨c, hf⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hstart := fixed_start hν (fun n => (hV n).2.1 x)
  let g : C(Vec d, ℝ) := ⟨⇑f, f.continuous⟩
  have hm (n : ℕ) : Martingale (stoppedPotentialProcess Q a (v n) g)
      canonicalFiltration (V n x).toMeasure := by
    apply hocc d hd (V n) (hV n) Q hc a ha f (v n) _ _ x
    · intro z hnot
      exact (congrFun (he n) z).trans (occupation_zero (hV n) a f z hnot)
    · exact fun z _ => congrFun (he n) z
  have H := martingale_limit hν hc ha hz hu (f := g) hf hv hlim hm
  exact recover hstart ha hz hu (f := g) hf H

/-- Smooth compact tests approximate zero-boundary data uniformly. -/
theorem approximate (f : C(Vec d, ℝ)) (hk : HasCompactSupport f)
    (hz : ∀ y ∉ Q, f y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : 𝓓(Q, ℝ), ∀ y, ‖f y - g y‖ ≤ ε := by
  let K := {y | ε / 2 ≤ ‖f y‖}
  have hc : IsCompact K := hk.of_isClosed_subset
    (isClosed_le continuous_const f.continuous.norm) (fun y hy =>
      subset_tsupport _ (norm_pos_iff.mp ((half_pos hε).trans_le hy)))
  have hs : K ⊆ (Q : Set (Vec d)) := by
    intro y hy
    by_contra hn
    have hh : ε / 2 ≤ ‖f y‖ := hy
    rw [hz y hn, norm_zero] at hh
    exact (half_pos hε).not_ge hh
  obtain ⟨u, hu, hku, hsupp, hb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hc Q.isOpen hs
  let F := u * f
  obtain ⟨g, hg, hd, ht⟩ := F.continuous.exists_contDiff_approx ⊤ continuous_const
    (fun _ => half_pos hε)
  have ht' : Function.support g ⊆ Function.support u :=
    ht.trans (fun y hy h => hy (by simp [F, show u y = 0 from h]))
  refine ⟨⟨g, hg, (show HasCompactSupport u from ?_).mono ht', (closure_mono ht').trans hsupp⟩, ?_⟩
  · exact hku
  intro y
  change ‖f y - g y‖ ≤ ε
  have he : ‖f y - F y‖ ≤ ε / 2 := by
    by_cases hy : y ∈ K
    · simp [F, show u y = 1 from hu hy, (half_pos hε).le]
    · have hsmall : ‖f y‖ ≤ ε / 2 := le_of_not_ge hy
      rw [show f y - F y = (1 - u y) * f y by simp [F, sub_mul], norm_mul,
        Real.norm_of_nonneg (sub_nonneg.mpr (hb y).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hb y).1)).trans hsmall
  rw [← dist_eq_norm]
  exact (dist_triangle _ (F y) _).trans (by
    rw [dist_eq_norm, dist_comm (F y)]
    exact (add_le_add he (hd y).le).trans (add_halves ε).le)

variable {a : ℝ}

/-- The discounted occupation is a contraction up to the inverse discount. -/
theorem occupation_dist (μ : PathLaw d) (ha : 0 < a) {f g : C(Vec d, ℝ)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ y, ‖f y - g y‖ ≤ ε) :
    dist (∫ w, occupationIntegral Q a f w ∂μ.toMeasure)
      (∫ w, occupationIntegral Q a g w ∂μ.toMeasure) ≤ ε * a⁻¹ := by
  have hi (u : C(Vec d, ℝ)) (hu : HasCompactSupport u) :
      Integrable (occupationIntegral Q a u) μ.toMeasure := by
    obtain ⟨b, hb⟩ := hu.exists_bound_of_continuous u.continuous
    exact Integrable.of_bound (Stopped.measurable_occupationIntegral_stopped Q.isOpen a
      u.continuous.measurable).aestronglyMeasurable _
      (Eventually.of_forall (Stopped.norm_occupationIntegral_stopped_le ha
        ((norm_nonneg _).trans (hb 0)) hb))
  rw [dist_eq_norm, ← integral_sub (hi f hf) (hi g hg)]
  refine (norm_integral_le_of_norm_le_const (C := ε * a⁻¹) ?_).trans (by simp)
  apply Eventually.of_forall
  intro w
  have hj (u : C(Vec d, ℝ)) (hu : HasCompactSupport u) :=
    hu.exists_bound_of_continuous u.continuous
  obtain ⟨b, hb⟩ := hj f hf
  obtain ⟨c, hc⟩ := hj g hg
  rw [Stopped.occupationIntegral_eq_stoppedObservation,
    Stopped.occupationIntegral_eq_stoppedObservation,
    ← integral_sub
      (Stopped.integrable_stopped_discount Q.isOpen ha f.continuous.measurable
        ((norm_nonneg _).trans (hb 0)) hb w)
      (Stopped.integrable_stopped_discount Q.isOpen ha g.continuous.measurable
        ((norm_nonneg _).trans (hc 0)) hc w)]
  have hh := Stopped.norm_occupationIntegral_stopped_le (Q := (Q : Set (Vec d)))
    (f := fun y => f y - g y) ha he h w
  rw [Stopped.occupationIntegral_eq_stoppedObservation] at hh
  convert hh using 2
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  simp only [Stopped.stoppedObservation]
  split <;> simp [mul_sub]

/-- Proposition 2.9(i). Two uniform contractions agreeing in the limit
on smooth compact tests agree for every continuous zero-boundary datum. -/
theorem density_transfer (μ : PathLaw d) (ν : ℕ → PathLaw d) (ha : 0 < a)
    (h : ∀ g : 𝓓(Q, ℝ), Tendsto (fun n =>
      ∫ w, occupationIntegral Q a (⇑g) w ∂(ν n).toMeasure) atTop
      (𝓝 (∫ w, occupationIntegral Q a (⇑g) w ∂μ.toMeasure)))
    (f : C(Vec d, ℝ)) (hk : HasCompactSupport f) (hz : ∀ y ∉ Q, f y = 0) :
    Tendsto (fun n => ∫ w, occupationIntegral Q a f w ∂(ν n).toMeasure) atTop
      (𝓝 (∫ w, occupationIntegral Q a f w ∂μ.toMeasure)) := by
  let R (ρ : PathLaw d) (v : Vec d → ℝ) := ∫ w, occupationIntegral Q a v w ∂ρ.toMeasure
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg⟩ := approximate f hk hz (mul_pos (show 0 < ε / 3 by positivity) ha)
  have he (ρ : PathLaw d) : dist (R ρ f) (R ρ g) ≤ ε / 3 := by
    have hu := occupation_dist (Q := Q) ρ ha hk
      (g := ⟨⇑g, g.continuous⟩) g.hasCompactSupport (by positivity : 0 ≤ ε / 3 * a) hg
    rwa [mul_inv_cancel_right₀ ha.ne'] at hu
  filter_upwards [Metric.tendsto_nhds.mp (h g) (ε / 3) (by positivity)] with n hn
  change dist (R (ν n) f) (R μ f) < ε
  change dist (R (ν n) g) (R μ g) < ε / 3 at hn
  have hh := dist_triangle (R (ν n) f) (R (ν n) g) (R μ f)
  have hi := dist_triangle (R (ν n) g) (R μ g) (R μ f)
  rw [dist_comm (R μ g)] at hi
  linarith [he (ν n), he μ]

end

end SpontaneousStochasticity.Deductions.Occupation
