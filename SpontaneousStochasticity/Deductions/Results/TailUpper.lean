module

public import SpontaneousStochasticity.Deductions.Results.Thresholds
public import SpontaneousStochasticity.TailsTheorem.Carrier
public import SpontaneousStochasticity.TailsTheorem.Quenched
public import SpontaneousStochasticity.Chain.Annealed
import all SpontaneousStochasticity.Deductions.InterfacesSteps

public import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.TailsTheorem.Carrier
import SpontaneousStochasticity.TailsTheorem.Quenched
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.Chain.Annealed

/-! # Annealed and quenched upper tails from the centered exit estimates -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Filter Homogenization MarkovProcess MeasureTheory Set TailsTheorem
open Algsuperdiff.Frozen.Assumptions PathResults Interfaces.Event
open scoped ENNReal NNReal

private theorem tails_direction_le_displacement {d : ℕ} (e x : Vec d) (he : euclideanNorm e = 1) :
    vecDot e x ≤ euclideanNorm x := by
  have hn (y : Vec d) : euclideanNorm y = Book.Ch02.vecNorm y := by
    rw [← Real.sqrt_sq (Book.Ch02.vecNorm_nonneg y), Book.Ch02.vecNorm_sq_eq_vecNormSq]
    rfl
  have he' : Book.Ch02.vecNorm e = 1 := (hn e).symm.trans he
  refine (le_abs_self _).trans ?_
  simpa only [he', one_mul, ← hn x] using Book.Ch02.abs_vecDot_le_vecNorm_mul_vecNorm e x

private theorem tails_zero_mem_cube {d : ℕ} (m : ℤ) :
    (0 : Vec d) ∈ openCube 0 ((3 : ℝ) ^ (m - 1)) := by
  intro i _
  have hp : 0 < (3 : ℝ) ^ (m - 1) := zpow_pos (by norm_num) _
  constructor <;> linarith only [hp]

private theorem tails_average_on_threshold {d : ℕ}
    (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    {L : A → Vec d → PathLaw d}
    (hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    {G : Set (ContinuousPath (Vec d))} (hG : MeasurableSet G)
    {H : Set (ShellSequence d)} (hH : MeasurableSet H) {p : ℝ≥0∞}
    (hgood : ∀ j : A, j.1 ∉ H → (L j 0).toMeasure G ≤ p) :
    (annealedPathLaw P hA hfull L hMeas).toMeasure G ≤ p + P.toMeasure H := by
  let μ := P.toMeasure.comap ((↑) : A → ShellSequence d)
  let bad : Set A := Subtype.val ⁻¹' H
  have hbad : MeasurableSet bad := measurable_subtype_coe hH
  have hμ : μ univ = 1 := by
    have h := congrArg (fun M : Measure (ShellSequence d) => M univ)
      (tails_full_subtype_map P hA hfull)
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at h
    exact h.trans (measure_univ (μ := P.toMeasure))
  have hbadμ : μ bad = P.toMeasure H := by
    have h := congrArg (fun M : Measure (ShellSequence d) => M H)
      (tails_full_subtype_map P hA hfull)
    rw [Measure.map_apply measurable_subtype_coe hH] at h
    exact h
  rw [Chain.chain_annealed_apply P hA hfull hMeas hG]
  calc
    _ ≤ ∫⁻ j : A, p + bad.indicator 1 j ∂μ := by
      apply lintegral_mono
      intro j
      change (L j 0).toMeasure G ≤ p + bad.indicator 1 j
      by_cases hj : j ∈ bad
      · rw [indicator_of_mem hj, Pi.one_apply]
        exact ((measure_mono (subset_univ G)).trans_eq (measure_univ (μ := (L j 0).toMeasure))).trans
          (le_add_self : (1 : ℝ≥0∞) ≤ p + 1)
      · rw [indicator_of_notMem hj, add_zero]
        exact hgood j hj
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, hμ, mul_one,
        lintegral_indicator_one hbad, hbadμ]

private theorem tails_annealed_centered {d : ℕ} (hd : 2 ≤ d) {gamma cstar c C : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (hc : 0 < c) (hC : 0 < C) (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hfull : P.toMeasure A = 1)
    {L : A → Vec d → PathLaw d}
    (hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L))
    (S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞) (hS : ∀ m l, Measurable (S m l))
    (htail : ∀ (m : ℤ) (l : ℕ+) (u : ℝ), 0 ≤ u →
      P.toMeasure {j | ENNReal.ofReal u < S m l j} ≤ ENNReal.ofReal (C * Real.exp (-c * u)))
    (hExit : ∀ (j : A) (m : ℤ) (t : ℝ≥0), 0 < t →
      Interfaces.Event.limitThresholdLiminf S m j.1 <
        ENNReal.ofReal (Interfaces.Exitlimit.inviscidExitExponent cstar gamma m t) →
      (L j 0).toMeasure {w | ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - 0)} ≤
        ENNReal.ofReal (Real.exp (-c * Interfaces.Exitlimit.inviscidExitExponent cstar gamma m t)))
    (t : ℝ≥0) (ht : 0 < t) (e : Vec d) (he : euclideanNorm e = 1) (r : ℝ) (hr : 1 ≤ r) :
    let q := (2 - gamma) / (1 - gamma)
    let k := min 1 (Real.sqrt cstar) * (1 / (3 * Real.sqrt d)) ^ (3 : ℝ)
    (annealedPathLaw P hA hfull L hMeas).toMeasure
      {w | r * inviscidSpreadingLength hg hcstar t < vecDot e (w t)} ≤
        ENNReal.ofReal ((C + 1) * Real.exp (-(c * k / 2) * r ^ q)) := by
  intro q k
  let R := inviscidSpreadingLength hg hcstar t
  have hr' : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨m, hm, _, hb, _⟩ := tails_triadic_scale hd hg hcstar ht hr'
  let b := Interfaces.Exitlimit.inviscidExitExponent cstar gamma m t
  have hk : 0 < k := mul_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr hcstar))
    (Real.rpow_pos_of_pos (one_div_pos.mpr
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))))) _)
  have hbpos : 0 < b := (mul_pos hk (Real.rpow_pos_of_pos hr' _)).trans_le hb
  let H : Set (ShellSequence d) := {j | ENNReal.ofReal (b / 2) <
    Interfaces.Event.limitThresholdLiminf S m j}
  let G : Set (ContinuousPath (Vec d)) := {w | r * R < vecDot e (w t)}
  have hHm : Measurable (Interfaces.Event.limitThresholdLiminf S m) :=
    Measurable.liminf' (hS m) atTop_countable_basis (fun _ => Set.to_countable _)
  have hH : MeasurableSet H := measurableSet_lt measurable_const hHm
  have hG : MeasurableSet G := by
    apply measurableSet_lt measurable_const
    have hdot : Continuous (vecDot e) := by unfold vecDot; fun_prop
    exact (hdot.comp (ContinuousPath.continuous_eval t)).measurable
  have hp : P.toMeasure H ≤ ENNReal.ofReal (C * Real.exp (-c * (b / 2))) :=
    let h := Event.event_threshold_liminf_tail P S c C hS htail m (b / 2) (by positivity)
    h.1.trans h.2
  have hgood (j : A) (hj : j.1 ∉ H) : (L j 0).toMeasure G ≤ ENNReal.ofReal (Real.exp (-c * b)) := by
    have hle : Interfaces.Event.limitThresholdLiminf S m j.1 ≤ ENNReal.ofReal (b / 2) :=
      le_of_not_gt hj
    have hlt : ENNReal.ofReal (b / 2) < ENNReal.ofReal b :=
      (ENNReal.ofReal_lt_ofReal_iff hbpos).mpr (by linarith only [hbpos])
    have hsub : G ⊆ {w | ∃ s : ℝ≥0, s ≤ t ∧
        Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - 0)} := by
      intro w hw
      refine ⟨t, le_rfl, ?_⟩
      rw [sub_zero]
      exact (hm.trans_lt hw).trans_le (tails_direction_le_displacement e (w t) he)
    exact (measure_mono hsub).trans (hExit j m t ht (hle.trans_lt hlt))
  have hprob := tails_average_on_threshold P hA hfull hMeas hG hH hgood
  refine hprob.trans ((add_le_add_right hp _).trans ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let z := Real.exp (-(c * k / 2) * r ^ q)
  have hexp : Real.exp (-c * (b / 2)) ≤ z := by
    apply Real.exp_le_exp.mpr
    calc
      -c * (b / 2) = -(c / 2) * b := by ring
      _ ≤ -(c / 2) * (k * r ^ q) := mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr (div_nonneg hc.le (by norm_num)))
      _ = _ := by ring
  have hexp' : Real.exp (-c * b) ≤ z := by
    refine (Real.exp_le_exp.mpr ?_).trans hexp
    exact mul_le_mul_of_nonpos_left (by linarith only [hbpos]) (neg_nonpos.mpr hc.le)
  calc
    Real.exp (-c * b) + C * Real.exp (-c * (b / 2)) ≤ z + C * z :=
      add_le_add hexp' (mul_le_mul_of_nonneg_left hexp hC.le)
    _ = _ := by dsimp only [z]; ring

/-- Both upper bounds with a shared exponent constant and one common event for
the quenched clause. The sample carrier is restricted before applying the
centered exit estimate and averaging. -/
theorem tailsUpper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAr : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAr L)
            (hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            let q := (2 - gamma) / (1 - gamma)
            (∀ t : ℝ≥0, 0 < t → ∀ e : Vec d, euclideanNorm e = 1 → ∀ r : ℝ, 1 ≤ r →
              avg.toMeasure {w | r * inviscidSpreadingLength hg hcstar t < vecDot e (w t)} ≤
                ENNReal.ofReal (C * Real.exp (-c * r ^ q))) ∧
            ∃ B : Set (ShellSequence d), ∃ hBA : B ⊆ A,
              SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 ∧
              ∀ j, ∀ hj : j ∈ B, ∀ (x : Vec d) (t : ℝ≥0), 0 < t →
                limsup (fun r : ℝ => (Real.rpow r (-q) : EReal) *
                  ENNReal.log ((L ⟨j, hBA hj⟩ x).toMeasure
                    {w | r * inviscidSpreadingLength hg hcstar t < euclideanNorm (w t - x)}))
                  atTop ≤ ((-c) : EReal) := by
  obtain ⟨g, p, c, C, A₀, H, hc, hC, _, _, hthresholds⟩ := thresholds d hd cstar hcstar
  obtain ⟨a, ha, hevent⟩ := limitEvent d hd cstar hcstar c C hc hC
  let delta := p.delta.1
  let Creg := p.reg
  let C₀ := p.injection
  let ep := p.tolerance
  let k := min 1 (Real.sqrt cstar) * (1 / (3 * Real.sqrt (d : ℝ))) ^ (3 : ℝ)
  have hk : 0 < k := mul_pos (lt_min zero_lt_one (Real.sqrt_pos.mpr hcstar))
    (Real.rpow_pos_of_pos (one_div_pos.mpr
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < d by omega))))) _)
  refine ⟨g, c * k / 2, C + 1, by positivity, by positivity, ?_⟩
  intro gamma hgamma P hP hg viscous hvis A hAr L hL hMeas avg q
  obtain ⟨_, hV, hLimit, _⟩ := hthresholds gamma hgamma P hP
  let S := Interfaces.Event.centeredDyadicExitThreshold P hP delta Creg C₀ ep
  have heq (m : ℤ) (l : ℕ+) :
      threshold hP p (Cellprob.cellDyadicViscosity l.val) m 0 = S m l :=
    (hLimit viscous hvis A hAr L hL).1 m l
  let D (m : ℤ) (l : ℕ+) := OmegaReg d gamma
  have hD (m : ℤ) (l : ℕ+) :
      Interfaces.Event.isCenteredExitEvent hd hg cstar c P m l (S m l) (D m l) := by
    let ν := Cellprob.cellDyadicViscosity l.val
    obtain ⟨_, _, _, _, _, _, hp⟩ := hV ν m 0
    refine ⟨Model.omegaReg_measurableSet gamma, Model.omegaReg_measure_eq_one P hP, Subset.rfl, ?_⟩
    intro j neg sample signed t ht b hbound
    have hh : threshold hP p ν m 0 sample.1 ≤ ENNReal.ofReal b := by
      change threshold hP p (Cellprob.cellDyadicViscosity l.val) m 0 sample.1 ≤ _
      rw [heq m l]
      exact hbound
    exact hp sample (hh.trans_lt ENNReal.ofReal_lt_top) neg _
      (((viscousLaws.2 d hd gamma hg ν).2 signed).1) t ht hh
  have hS (m : ℤ) (l : ℕ+) : Measurable (S m l) := by
    rw [← heq m l]
    exact (hV (Cellprob.cellDyadicViscosity l.val) m 0).1
  have htail (m : ℤ) (l : ℕ+) (u : ℝ) (hu : 0 ≤ u) :
      P.toMeasure {j | ENNReal.ofReal u < S m l j} ≤
        ENNReal.ofReal (C * Real.exp (-c * u)) := by
    rw [← heq m l]
    exact (hV (Cellprob.cellDyadicViscosity l.val) m 0).2.2.2.2.1 u hu
  obtain ⟨hB, hfull, hsign, _, hsub, hlog⟩ :=
    hevent gamma hg P hP A hL.2.1 hL.2.2.1 delta Creg C₀ ep hS htail D hD
  let B := Interfaces.Event.omegaStar gamma a A S D
  have hBA : B ⊆ A := fun _ hj => (hsub hj).1
  let LB (j : B) := L (Set.inclusion hBA j)
  have hLB := tails_restrict_limit_family hBA hL hsign hB hfull
  have hMeasB : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry LB) :=
    hMeas.comp (((measurable_inclusion hBA).comp measurable_fst).prodMk measurable_snd)
  have hAvg : avg = annealedPathLaw P hB hfull LB hMeasB :=
    tails_annealed_restrict P hBA hL.2.1 hL.2.2.1 hB hfull hMeas hMeasB
  obtain ⟨heqB, _, _, hEx⟩ := hLimit viscous hvis B (hBA.trans hAr) LB hLB
  have hEqFun : (fun (m : ℤ) (l : ℕ+) =>
      threshold hP p (Cellprob.cellDyadicViscosity l.val) m 0) = S :=
    funext fun m => funext fun l => heqB m l
  dsimp only at hEx
  rw [hEqFun] at hEx
  constructor
  · intro t ht e he r hr
    rw [hAvg]
    exact tails_annealed_centered hd hg hcstar hc hC P hB hfull hMeasB S hS htail
      (fun j m t ht hb => hEx j m t ht hb 0 (tails_zero_mem_cube m) false) t ht e he r hr
  · refine ⟨B, hBA, hsign, hB, hfull, fun j hj x t ht => ?_⟩
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [tails_quenched_scale_eventually hd hg hcstar ha (hlog j hj) x t ht]
      with r hr
    obtain ⟨hr, m, hm, hx, hb, htrigger⟩ := hr
    have hex := hEx ⟨j, hj⟩ m t ht htrigger x hx false
    have htail' : (LB ⟨j, hj⟩ x).toMeasure
        {w | r * inviscidSpreadingLength hg hcstar t < euclideanNorm (w t - x)} ≤
        ENNReal.ofReal (Real.exp (-(c * k / 2) * r ^ q)) := by
      refine (measure_mono ?_).trans (hex.trans ?_)
      · exact fun _ hw => ⟨t, le_rfl, hm.trans_lt hw⟩
      · apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
        calc
          -c * Interfaces.Exitlimit.inviscidExitExponent cstar gamma m t ≤ -c * (k * r ^ q) :=
            mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr hc.le)
          _ = -(c * k) * r ^ q := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [mul_pos hc hk])
            (Real.rpow_nonneg hr.le _)
    exact tails_log_probability hr htail'

/-- The quenched part of the upper estimate on the common sign-invariant carrier. -/
theorem tailsQuenchedUpper : Interfaces.Tailroot.tailsQuenchedUpperStmt := by
  intro d hd cstar hcstar
  obtain ⟨g₀, c, _, hc, _, hupper⟩ := tailsUpper d hd cstar hcstar
  refine ⟨g₀, c, hc, ?_⟩
  intro gamma hgamma P hP hg viscous hvis A hAr L hL
  have hsel : selectedOnEvent hd hg hAr L :=
    fun j => LimitSelection.isSelectedPathLaw_of_isInviscidLimitFamily hd hg hvis hL j
  exact (hupper gamma hgamma P hP viscous hvis A hAr L hL
    (Event.selected_measurable viscousLaws hd hg hAr L hsel)).2

end SpontaneousStochasticity.Deductions.Results
