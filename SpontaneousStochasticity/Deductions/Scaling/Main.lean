module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.Interfaces.Gauss
public import SpontaneousStochasticity.Scale.Path
public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Shell.Restrictions
import SpontaneousStochasticity.Smallball.Estimate

/-! # Gaussian approximation at arbitrary scales and at zero viscosity -/

public section

namespace SpontaneousStochasticity.Deductions.Scaling

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MarkovProcess MeasureTheory ProbabilityTheory Set Filter
open PathResults Scale Viscous
open scoped ENNReal NNReal Topology BoundedContinuousFunction

noncomputable section

private def clock (γ : ℝ) (m : ℤ) : ℝ≥0 :=
  ((3 : ℝ) ^ ((2 - γ) * (m : ℝ))).toNNReal

private theorem clock_pos (γ : ℝ) (m : ℤ) : 0 < clock γ m :=
  Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

private theorem spreadingLength_div_clock {γ cstar : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (t : ℝ≥0) (m : ℤ) :
    inviscidSpreadingLength hg hc (t / clock γ m) =
      inviscidSpreadingLength hg hc t / (3 : ℝ) ^ m := by
  have hthree : 0 < (3 : ℝ) := by norm_num
  have hpow : 0 < Real.rpow 3 ((2 - γ) * (m : ℝ)) := Real.rpow_pos_of_pos hthree _
  have hγ : 2 - γ ≠ 0 := by linarith [hg.2]
  have hcast : ((clock γ m : ℝ≥0) : ℝ) = Real.rpow 3 ((2 - γ) * (m : ℝ)) :=
    Real.coe_toNNReal _ hpow.le
  unfold inviscidSpreadingLength
  rw [NNReal.coe_div, hcast, ← mul_div_assoc]
  simp only [Real.rpow_eq_pow] at hpow ⊢
  rw [Real.div_rpow (by positivity) hpow.le,
    ← Real.rpow_mul hthree.le, show (2 - γ) * (m : ℝ) * (1 / (2 - γ)) = (m : ℝ) by
      field_simp, Real.rpow_intCast]

private theorem unitTimeScale {R : ℝ} {m : ℤ}
    (hm : Interfaces.Gauss.isGaussianTimeScale R m) :
    Interfaces.Gauss.isGaussianTimeScale (R / (3 : ℝ) ^ m) 0 := by
  have hs : 0 < (3 : ℝ) ^ m := zpow_pos (by norm_num) _
  constructor
  · rw [zpow_zero, le_div_iff₀ hs, one_mul]
    exact hm.1
  · rw [zero_add, zpow_one, div_lt_iff₀ hs]
    simpa only [zpow_add₀ (show (3 : ℝ) ≠ 0 by norm_num), zpow_one, mul_comm] using hm.2

private theorem normalizedMarginal_pullback {d : ℕ} {γ cstar : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (t : ℝ≥0) (ht : 0 < t)
    (m : ℤ) (L : PathLaw d) :
    rescaledTimeLaw hg hc (t / clock γ m) (div_pos ht (clock_pos γ m))
        (L.map (affinePullbackPath 0 ((3 : ℝ) ^ m) (clock γ m))) =
      rescaledTimeLaw hg hc t ht L := by
  have hs : (3 : ℝ) ^ m ≠ 0 := zpow_ne_zero _ (by norm_num)
  have ht' : clock γ m * (t / clock γ m) = t := by
    rw [mul_comm, div_mul_cancel₀ _ (clock_pos γ m).ne']
  have hf : Continuous (fun w : ContinuousPath (Vec d) =>
      (inviscidSpreadingLength hg hc (t / clock γ m))⁻¹ •
        ContinuousPath.eval (t / clock γ m) w) :=
    (continuous_const_smul (T := Vec d) (inviscidSpreadingLength hg hc (t / clock γ m))⁻¹).comp
      (ContinuousPath.continuous_eval _)
  apply ProbabilityMeasure.toMeasure_injective
  change (L.toMeasure.map (affinePullbackPath 0 ((3 : ℝ) ^ m) (clock γ m))).map _ =
    L.toMeasure.map _
  rw [Measure.map_map hf.measurable (continuous_affinePullbackPath _ _ _).measurable]
  congr 1
  funext w
  change (inviscidSpreadingLength hg hc (t / clock γ m))⁻¹ •
      (((3 : ℝ) ^ m)⁻¹ • (w (clock γ m * (t / clock γ m)) - 0)) =
    (inviscidSpreadingLength hg hc t)⁻¹ • w t
  rw [ht', sub_zero, spreadingLength_div_clock hg hc t m, smul_smul, inv_div,
    div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hs, one_mul]

private theorem viscousEvent {d : ℕ} {γ cstar Cd C e q : ℝ}
    (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar)
    (P : ProbabilityMeasure (ShellSequence d))
    (t : ℝ≥0) (ht : 0 < t) (m : ℤ)
    (hm : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc t) m)
    (hpres : MeasurePreserving (Shell.dilate γ m) P.toMeasure P.toMeasure)
    (hdilate : ∀ (j : OmegaReg d γ) (ν : {v : ℝ // 0 < v}),
      let s : ℝ := (3 : ℝ) ^ m
      let T : ℝ := (3 : ℝ) ^ ((2 - γ) * (m : ℝ))
      let ν' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-γ * (m : ℝ)) * ν.1,
        mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) ν.2⟩
      (livePathLawFor hd hg j ν (s • (0 : Vec d))).map (affinePullbackPath 0 s T.toNNReal) =
        livePathLawFor hd hg (Gauge.dilateOmegaReg m j) ν' 0)
    (hunit : ∀ (u : ℝ≥0) (hu : 0 < u),
      Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc u) 0 →
      ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 →
      ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
        MeasurableSet E ∧ ENNReal.ofReal q ≤ P.toMeasure E ∧
        ∀ j, ∀ hj : j ∈ E, gaussianBounds Cd C e
          (rescaledTimeLaw hg hc u hu (livePathLawFor hd hg ⟨j, hE hj⟩ ν 0)))
    (ν : Ioi (0 : ℝ)) (hν : ν.1 ≤ Real.rpow 3 (γ * (m : ℝ))) :
    ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
      MeasurableSet E ∧ ENNReal.ofReal q ≤ P.toMeasure E ∧
      ∀ j, ∀ hj : j ∈ E, gaussianBounds Cd C e
        (rescaledTimeLaw hg hc t ht (livePathLawFor hd hg ⟨j, hE hj⟩ ν 0)) := by
  let u := t / clock γ m
  have hu : 0 < u := div_pos ht (clock_pos γ m)
  have hscale : Interfaces.Gauss.isGaussianTimeScale (inviscidSpreadingLength hg hc u) 0 := by
    change Interfaces.Gauss.isGaussianTimeScale
      (inviscidSpreadingLength hg hc (t / clock γ m)) 0
    rw [spreadingLength_div_clock]
    exact unitTimeScale hm
  let ν' : Ioi (0 : ℝ) := ⟨(3 : ℝ) ^ (-γ * (m : ℝ)) * ν.1,
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ν.2⟩
  have hν' : ν'.1 ≤ 1 := by
    have hcap : 0 < Real.rpow 3 (γ * (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    change (3 : ℝ) ^ (-γ * (m : ℝ)) * ν.1 ≤ 1
    rw [neg_mul, Real.rpow_neg (by norm_num),
      inv_mul_le_one₀ (Real.rpow_eq_pow _ _ ▸ hcap)]
    simpa only [Real.rpow_eq_pow] using hν
  obtain ⟨E, hE, hEm, hEp, hgood⟩ := hunit u hu hscale ν' hν'
  let F := Shell.dilate γ m ⁻¹' E
  have hF : F ⊆ OmegaReg d γ := fun j hj => (Model.omegaReg_dilate_iff m j).1 (hE hj)
  refine ⟨F, hF, hpres.measurable hEm, ?_, ?_⟩
  · rwa [hpres.measure_preimage hEm.nullMeasurableSet]
  · intro j hj
    have heq := hdilate ⟨j, hF hj⟩ ν
    dsimp only at heq
    rw [smul_zero] at heq
    change (livePathLawFor hd hg ⟨j, hF hj⟩ ν 0).map
        (affinePullbackPath 0 ((3 : ℝ) ^ m) (clock γ m)) =
      livePathLawFor hd hg ⟨Shell.dilate γ m j, hE hj⟩ ν' 0 at heq
    have hL := normalizedMarginal_pullback hg hc t ht m (livePathLawFor hd hg ⟨j, hF hj⟩ ν 0)
    rw [heq] at hL
    rw [← hL]
    exact hgood (Shell.dilate γ m j) hj

private theorem rescaledMarginal_tendsto {d : ℕ} {γ cstar : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (t : ℝ≥0) (ht : 0 < t)
    {P : ProbabilityMeasure (ShellSequence d)}
    {V : OmegaReg d γ → Ioi (0 : ℝ) → Vec d → PathLaw d}
    {A : Set (ShellSequence d)} {hA : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P V A hA L) (j : A)
    (ν : ℕ → Ioi (0 : ℝ)) (hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0)) :
    Tendsto (fun n => rescaledTimeLaw hg hc t ht (V ⟨j.1, hA j.2⟩ (ν n) 0)) atTop
      (𝓝 (rescaledTimeLaw hg hc t ht (L j 0))) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have hpath : Tendsto (fun n => LevyProkhorov.ofMeasure (V ⟨j.1, hA j.2⟩ (ν n) 0)) atTop
      (𝓝 (LevyProkhorov.ofMeasure (L j 0))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hL.2.2.2 j {0} isCompact_singleton ε hε
    filter_upwards [hν.eventually_lt_const hδ] with n hn
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    exact hclose (ν n) hn 0 (mem_singleton _)
  have hweak := LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hpath
  exact (ProbabilityMeasure.continuous_map
    ((ContinuousPath.continuous_eval t).const_smul
      (inviscidSpreadingLength hg hc t)⁻¹)).continuousAt.tendsto.comp hweak

private theorem gaussianDist_le_of_tendsto {d : ℕ} {ε : ℝ}
    {μ : ℕ → ProbabilityMeasure (Vec d)} {μ₀ : ProbabilityMeasure (Vec d)}
    (hμ : Tendsto μ atTop (𝓝 μ₀))
    (hgood : ∀ n, boundedLipschitzDist (μ n) (Sharp.normal d) ≤ ε) :
    boundedLipschitzDist μ₀ (Sharp.normal d) ≤ ε := by
  unfold boundedLipschitzDist
  apply csSup_le
  · exact ⟨_, ⟨0, 0, le_rfl, by simp, by simp, rfl⟩⟩
  · rintro _ ⟨f, K, hK, hf, hLip, rfl⟩
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f).sub_const
      (∫ x, f x ∂(Sharp.normal d).toMeasure)
    refine le_of_tendsto' h.abs fun n => ?_
    apply le_trans _ (hgood n)
    unfold boundedLipschitzDist
    refine le_csSup ⟨2, ?_⟩ ⟨f, K, hK, hf, hLip, rfl⟩
    rintro _ ⟨g, M, hM, hg, _, rfl⟩
    have hnorm : ‖g‖ ≤ 1 := by linarith
    have hbound (ρ : ProbabilityMeasure (Vec d)) : |∫ x, g x ∂ρ.toMeasure| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (g.norm_integral_le_norm ρ.toMeasure).trans hnorm
    calc
      _ ≤ |∫ x, g x ∂(μ n).toMeasure| + |∫ x, g x ∂(Sharp.normal d).toMeasure| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hbound _) (hbound _)
      _ = 2 := by norm_num

private theorem gaussianBounds_of_ramp {d : ℕ} {Cd C D e : ℝ}
    (hD : 0 < D) (hC : 0 < C) (he : 0 ≤ e)
    (hball : ∀ (μ : ProbabilityMeasure (Vec d)) (y : Vec d) (r : ℝ), 0 < r →
      μ.toMeasure {z | euclideanDist z y ≤ r} ≤ ENNReal.ofReal
        (D * (r ^ d + boundedLipschitzDist μ (Sharp.normal d) ^ ((d : ℝ) / (d + 1)))))
    (μ : ProbabilityMeasure (Vec d))
    (hμ : boundedLipschitzDist μ (Sharp.normal d) ≤ C * e) :
    gaussianBounds (max Cd D) (max C (D * C ^ ((d : ℝ) / (d + 1)))) e μ := by
  let a := (d : ℝ) / (d + 1)
  have ha : 0 ≤ a := by positivity
  refine ⟨hμ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he), ?_⟩
  intro r hr y
  have hdist : 0 ≤ boundedLipschitzDist μ (Sharp.normal d) := by
    unfold boundedLipschitzDist
    exact Real.sSup_nonneg (by rintro _ ⟨f, K, _, _, _, rfl⟩; exact abs_nonneg _)
  have hpow : boundedLipschitzDist μ (Sharp.normal d) ^ a ≤ C ^ a * e ^ a := by
    rw [← Real.mul_rpow hC.le he]
    exact Real.rpow_le_rpow hdist hμ ha
  refine (hball μ y r hr).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le _))
    ((mul_le_mul_of_nonneg_left hpow hD.le).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg he _)))

private theorem limitEvent {d : ℕ} {γ cstar Cd C D e q cap : ℝ} (hcap : 0 < cap)
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < cstar) (t : ℝ≥0) (ht : 0 < t)
    {P : ProbabilityMeasure (ShellSequence d)}
    {V : OmegaReg d γ → Ioi (0 : ℝ) → Vec d → PathLaw d}
    {A : Set (ShellSequence d)} {hA : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P V A hA L)
    (hviscous : ∀ ν : Ioi (0 : ℝ), ν.1 ≤ cap →
      ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
        MeasurableSet E ∧ ENNReal.ofReal q ≤ P.toMeasure E ∧
        ∀ j, ∀ hj : j ∈ E, gaussianBounds Cd C e
          (rescaledTimeLaw hg hc t ht (V ⟨j, hE hj⟩ ν 0)))
    (hD : 0 < D) (hC : 0 < C) (he : 0 ≤ e)
    (hball : ∀ (μ : ProbabilityMeasure (Vec d)) (y : Vec d) (r : ℝ), 0 < r →
      μ.toMeasure {z | euclideanDist z y ≤ r} ≤ ENNReal.ofReal
        (D * (r ^ d + boundedLipschitzDist μ (Sharp.normal d) ^ ((d : ℝ) / (d + 1))))) :
    ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ A,
      MeasurableSet E ∧ ENNReal.ofReal q ≤ P.toMeasure E ∧
      ∀ j, ∀ hj : j ∈ E, gaussianBounds (max Cd D) (max C (D * C ^ ((d : ℝ) / (d + 1)))) e
        (rescaledTimeLaw hg hc t ht (L ⟨j, hE hj⟩ 0)) := by
  let ν : ℕ → Ioi (0 : ℝ) := fun n => ⟨cap * (1 / 2 : ℝ) ^ n, by
    exact mem_Ioi.mpr (by positivity)⟩
  have hνcap (n : ℕ) : (ν n).1 ≤ cap := by
    change cap * (1 / 2 : ℝ) ^ n ≤ cap
    exact mul_le_of_le_one_right hcap.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul cap
  choose E hE hEm hEp hgood using fun n => hviscous (ν n) (hνcap n)
  let tail : ℕ → Set (ShellSequence d) := fun n => ⋃ k ≥ n, E k
  have htailm (n : ℕ) : MeasurableSet (tail n) := MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ : n ≤ k => hEm k
  have htail : Antitone tail := by
    intro n k hnk j hj
    simp only [tail, mem_iUnion] at hj ⊢
    obtain ⟨l, hkl, hj⟩ := hj
    exact ⟨l, hnk.trans hkl, hj⟩
  have hmass : ENNReal.ofReal q ≤ P.toMeasure (⋂ n, tail n) := by
    rw [htail.measure_iInter (fun n => (htailm n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun n => (hEp n).trans (measure_mono
      (subset_iUnion₂_of_subset n le_rfl (subset_refl _)))
  have hnull : P.toMeasure Aᶜ = 0 := by
    rw [measure_compl hL.2.1 (measure_ne_top _ _), hL.2.2.1, measure_univ, tsub_self]
  refine ⟨(⋂ n, tail n) ∩ A, inter_subset_right, (MeasurableSet.iInter htailm).inter hL.2.1,
    ?_, ?_⟩
  · rwa [measure_inter_conull hnull]
  · intro j hj
    have hfrequent : ∃ᶠ n in atTop, j ∈ E n := by
      rw [frequently_atTop]
      intro n
      obtain ⟨k, hk, hj⟩ := by simpa only [tail, mem_iUnion] using mem_iInter.mp hj.1 n
      exact ⟨k, hk, hj⟩
    obtain ⟨k, hk, hsuccess⟩ := extraction_of_frequently_atTop hfrequent
    apply gaussianBounds_of_ramp hD hC he hball
    apply gaussianDist_le_of_tendsto
      (rescaledMarginal_tendsto hg hc t ht hL ⟨j, hj.2⟩ (ν ∘ k) (hν.comp hk.tendsto_atTop))
    exact fun n => (hgood (k n) j (hsuccess n)).1

/-- Proposition 2.10. Triadic dilation transfers the unit-scale estimate to every
positive time. The limit law satisfies the same bounds on a limsup event. -/
theorem gaussianApproximation (hunit : unitGaussianStmt)
    (hdilate : ∀ {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
      (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
      (nu : {v : ℝ // 0 < v}) (l : ℤ) (x : Vec d),
      let s : ℝ := (3 : ℝ) ^ l
      let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
      let nu' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-gamma * (l : ℝ)) * nu.1,
        mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) nu.2⟩
      (livePathLawFor hd hgamma j nu (s • x)).map (affinePullbackPath 0 s t.toNNReal) =
        livePathLawFor hd hgamma (Gauge.dilateOmegaReg l j) nu' x)
    (hshell : ∀ {d : ℕ} {gamma cstar : ℝ} (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d gamma cstar P →
      (∀ v : Vec d, MeasurePreserving (ShellField.translateSequence v) P.toMeasure P.toMeasure ∧
        Function.Bijective (ShellField.translateSequence (d := d) v)) ∧
      (∀ l : ℤ, MeasurePreserving (Shell.dilate gamma l) P.toMeasure P.toMeasure ∧
        Function.Bijective (Shell.dilate (d := d) gamma l)) ∧
      (MeasurePreserving ShellField.negateSequence P.toMeasure P.toMeasure ∧
        Function.Bijective (ShellField.negateSequence (d := d))) ∧
      (∀ (l l' : ℤ) (j : ShellSequence d),
        Shell.dilate gamma l (Shell.dilate gamma l' j) = Shell.dilate gamma (l + l') j) ∧
      (∀ (v : Vec d) (l : ℤ) (j : ShellSequence d),
        Shell.dilate gamma l (ShellField.translateSequence ((3 : ℝ) ^ l • v) j) =
          ShellField.translateSequence v (Shell.dilate gamma l j)) ∧
      (∀ (v : Vec d) (j : ShellSequence d),
        ShellField.translateSequence v (ShellField.negateSequence j) =
          ShellField.negateSequence (ShellField.translateSequence v j)) ∧
      (∀ (l : ℤ) (j : ShellSequence d),
        Shell.dilate gamma l (ShellField.negateSequence j) =
          ShellField.negateSequence (Shell.dilate gamma l j)) ∧
      Measurable (fun p : ShellSequence d × Vec d => ShellField.translateSequence p.2 p.1) ∧
      ∀ r : ℤ, Indep (Shell.lowerSigma r (Set.univ : Set (Vec d)))
        (Shell.upperSigma r) P.toMeasure ∧
        ∀ (k : ℕ) (U : Fin k → Set (Vec d)), (∀ i, MeasurableSet (U i)) →
          (Pairwise fun i j =>
            ∀ ⦃x y⦄, x ∈ U i → y ∈ U j →
              Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y)) →
          iIndep (fun i => Shell.lowerSigma r (U i)) P.toMeasure) :
    gaussianApproximationStmt := by
  intro d hd
  obtain ⟨Cd, hCd, hunit⟩ := hunit d hd
  obtain ⟨D, hD, hball⟩ := Smallball.smallball_gaussianLaw_two d
  refine ⟨max Cd D, hCd.trans_le (le_max_left _ _), ?_⟩
  intro cstar hc
  obtain ⟨g, C, hC, hunit⟩ := hunit cstar hc
  let C' := max C (D * C ^ ((d : ℝ) / (d + 1)))
  have hCC' : C ≤ C' := le_max_left _ _
  refine ⟨g, C', hC.trans_le hCC', ?_⟩
  intro γ hγ P hP
  dsimp only
  intro t ht m hm p hp
  let hg : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
  have hviscous := viscousEvent hd hg hc P t ht m hm ((hshell P hP).2.1 m).1
    (fun j ν => hdilate hd hg j ν m 0)
    (fun u hu hscale => hunit γ hγ P hP u hu hscale p hp)
  have he : 0 ≤ gaussianError γ p := by
    unfold gaussianError
    positivity
  constructor
  · intro ν hν
    obtain ⟨E, hE, hEm, hEp, hgood⟩ := hviscous ν hν
    refine ⟨E, hE, hEm, hEp, fun j hj => ?_⟩
    obtain ⟨hbl, hb⟩ := hgood j hj
    refine ⟨hbl.trans (mul_le_mul_of_nonneg_right hCC' he), fun r hr y =>
      (hb r hr y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le _))
      (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg he _))
  · intro A hA L hL
    exact limitEvent (Real.rpow_pos_of_pos (by norm_num) _) hg hc t ht hL hviscous hD hC he hball

end

end SpontaneousStochasticity.Deductions.Scaling
