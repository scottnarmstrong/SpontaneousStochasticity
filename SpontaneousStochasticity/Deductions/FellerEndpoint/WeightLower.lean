module

public import SpontaneousStochasticity.Interfaces.Occupation
import SpontaneousStochasticity.KBridge.Occupation
import SpontaneousStochasticity.Resolvent.Killed.Iterated
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Occupation
import SpontaneousStochasticity.Stopped.Occupation
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # A strictly positive interior lower bound for the reversed weight -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace Stopped
open scoped BoundedContinuousFunction ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

def survives (O : Set (Vec d)) (t : ℝ≥0) : Set (ContinuousPath (Vec d)) :=
  {w | (t : ℝ≥0∞) < ContinuousPath.exitTime O w}

private theorem survives_open {O : Set (Vec d)} (hO : IsOpen O) (t : ℝ≥0) :
    IsOpen (survives O t) := by
  have he : survives O t = {w : ContinuousPath (Vec d) | MapsTo w (Iic t) O} := by
    ext w
    simp only [survives, Set.mem_ofPred, ← not_le, ContinuousPath.exitTime_le_iff_mem_hitsSetBy O hO]
    change (¬ ∃ s : Iic t, w s ∉ O) ↔ _
    simp only [not_exists, not_not, MapsTo, Subtype.forall]
  rw [he]
  have hK : IsCompact (Iic t) := by
    rw [show Iic t = Icc 0 t by ext s; simp]
    exact isCompact_Icc
  exact ContinuousMap.isOpen_setOfPred_mapsTo hK hO

private def smallTime (n : ℕ) : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩

private theorem positive_survival (P : PathLaw d) {O : Set (Vec d)} (hO : IsOpen O)
    (x : Vec d) (hx : x ∈ O) (hstart : P.toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1) :
    ∃ t : ℝ≥0, 0 < t ∧ 0 < P.toMeasure (survives O t) := by
  have hcover : {w : ContinuousPath (Vec d) | w 0 = x} ⊆ ⋃ n, survives O (smallTime n) := by
    intro w hw
    have hp : 0 < ContinuousPath.exitTime O w :=
      (ContinuousPath.exitTime_pos_iff O hO w).mpr (show w 0 ∈ O by rw [hw]; exact hx)
    by_cases h : ContinuousPath.exitTime O w = ⊤
    · exact mem_iUnion.mpr ⟨0, by simp [survives, h]⟩
    · have hpos : 0 < (ContinuousPath.exitTime O w).toReal := ENNReal.toReal_pos hp.ne' h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change ((smallTime n : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime O w
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal h, ENNReal.ofReal_lt_ofReal_iff hpos]
      exact hn
  have hmass := measure_mono (μ := P.toMeasure) hcover
  rw [hstart] at hmass
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (show P.toMeasure (⋃ n, survives O (smallTime n)) ≠ 0 from ne_of_gt (zero_lt_one.trans_le hmass))
  exact ⟨smallTime n, by change 0 < (1 / ((n : ℝ) + 1)); positivity, hn⟩

/-- A nonnegative load equal to one on a neighborhood of the start has a lower
bound in terms of any positive survival time in that neighborhood. -/
theorem killedMean_survival_lower (P : PathLaw d) {O : Set (Vec d)}
    {Q : Opens (Vec d)} (hO : IsOpen O) (hOQ : O ⊆ (Q : Set (Vec d)))
    (f : Vec d →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hfone : ∀ x ∈ O, f x = 1)
    (t : ℝ≥0) :
    (t : ℝ) * Real.exp (-2 * (t : ℝ)) * (P.toMeasure (survives O t)).toReal ≤
      ∫ w, Viscous.occupationIntegral (Q : Set (Vec d)) 2 f w ∂P.toMeasure := by
  let c := (t : ℝ) * Real.exp (-2 * (t : ℝ))
  have hnon (w : ContinuousPath (Vec d)) :
      0 ≤ Viscous.occupationIntegral (Q : Set (Vec d)) 2 f w := by
    unfold Viscous.occupationIntegral
    exact integral_nonneg fun r => mul_nonneg (Real.exp_pos _).le (hf _)
  have hl (w : ContinuousPath (Vec d)) (hw : w ∈ survives O t) :
      c ≤ Viscous.occupationIntegral (Q : Set (Vec d)) 2 f w := by
    let I := Icc (0 : ℝ) (t : ℝ)
    have hQ : I ⊆ {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r < ContinuousPath.exitTime (Q : Set (Vec d)) w} := by
      intro r hr
      have hrt : ENNReal.ofReal r ≤ (t : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hr.2
      exact ⟨hr.1, hrt.trans_lt (hw.trans_le (ContinuousPath.exitTime_mono hOQ w))⟩
    have hEq (r : ℝ) (hr : r ∈ I) : f (w r.toNNReal) = 1 := by
      apply hfone
      apply ContinuousPath.mem_of_lt_exitTime O w
      exact (show ENNReal.ofReal r ≤ (t : ℝ≥0∞) by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hr.2).trans_lt hw
    have hi : IntegrableOn (fun r : ℝ => Real.exp (-2 * r) * f (w r.toNNReal))
        {r | 0 ≤ r ∧ ENNReal.ofReal r < ContinuousPath.exitTime (Q : Set (Vec d)) w} := by
      refine (((integrableOn_stopped_discount_exp (by norm_num : (0 : ℝ) < 2)).mul_const ‖f‖).mono_measure
        (Measure.restrict_mono (fun _ hr => hr.1) le_rfl)).mono' ?_ (.of_forall fun r => ?_)
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          (f.continuous.measurable.comp (w.continuous.measurable.comp measurable_real_toNNReal))).aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (Real.exp_pos _).le
    calc
      c = ∫ r in I, Real.exp (-2 * (t : ℝ)) := by
        simp [I, c, Measure.real, Real.volume_Icc, mul_comm]
      _ ≤ ∫ r in I, Real.exp (-2 * r) * f (w r.toNNReal) := by
        apply integral_mono_ae (integrable_const _) (hi.mono_set hQ)
        apply ae_restrict_of_forall_mem measurableSet_Icc
        intro r hr
        dsimp only
        rw [hEq r hr, mul_one]
        exact Real.exp_le_exp.mpr (by linarith [hr.2])
      _ ≤ _ := setIntegral_mono_set hi (.of_forall fun r => mul_nonneg (Real.exp_pos _).le (hf _))
        (.of_forall fun r hr => hQ hr)
  change c * (P.toMeasure (survives O t)).toReal ≤ _
  rw [mul_comm, ← Measure.real, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator (survives_open hO t).measurableSet]
  apply integral_mono_ae (integrable_const c |>.indicator (survives_open hO t).measurableSet)
  · exact Integrable.of_bound (measurable_occupationIntegral_stopped Q.isOpen 2 f.continuous.measurable).aestronglyMeasurable
      (‖f‖ * (2 : ℝ)⁻¹) (.of_forall (norm_occupationIntegral_stopped_le (by norm_num) (norm_nonneg _) f.norm_coe_le_norm))
  · exact .of_forall fun w => by
      by_cases hw : w ∈ survives O t
      · rw [indicator_of_mem hw]; exact hl w hw
      · rw [indicator_of_notMem hw]; exact hnon w

open Interfaces.Occupation Interfaces.Gridselect Interfaces.Closed Resolvent
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)

/-- The selected laws start at their prescribed point by weak convergence
on the closed event defined by evaluation at zero. -/
theorem selected_starts {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
    {hA : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hA L)
    (hvis : ∀ s ν, IsViscousPathFamily hg s ν (Viscous.livePathLawFor hd hg s ν)) :
    Interfaces.Event.selectedOnEvent hd hg hA L ∧
      ∀ j x, (L j x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 := by
  have hsel : Interfaces.Event.selectedOnEvent hd hg hA L := by
    intro j x
    let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
    let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
    apply e.isInducing.tendsto_nhds_iff.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hL.2.2.2 j {x} isCompact_singleton ε hε
    have hsmall : ∀ᶠ ν : Ioi (0 : ℝ) in comap Subtype.val (𝓝[>] (0 : ℝ)), (ν : ℝ) < δ :=
      preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
    filter_upwards [hsmall] with ν hν
    change levyProkhorovDist (Viscous.livePathLawFor hd hg ⟨j.1, hA j.2⟩ ν x).toMeasure (L j x).toMeasure < ε
    exact hclose ν hν x (mem_singleton x)
  refine ⟨hsel, fun j x => ?_⟩
  let V := Viscous.livePathLawFor hd hg ⟨j.1, hA j.2⟩
  let H := {w : ContinuousPath (Vec d) | w 0 = x}
  have hH : IsClosed H := isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const
  have hmass (ν : Ioi (0 : ℝ)) : (V ν x).toMeasure H = 1 :=
    (hvis ⟨j.1, hA j.2⟩ ν).1.choose_spec.2.2.1 x
  let ν (n : ℕ) : Ioi (0 : ℝ) :=
    ⟨1 / (n+1 : ℝ), by change 0 < 1 / (n+1 : ℝ); positivity⟩
  have hν : Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun i => (ν i).2⟩)
  have ht := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ((hsel j x).comp hν) hH
  change (limsup (fun n => (V (ν n) x).toMeasure H) atTop) ≤ (L j x).toMeasure H at ht
  simp only [hmass, limsup_const] at ht
  exact le_antisymm prob_le_one ht

private theorem mean_pos {K O : Set (Vec d)} (hKO : K ⊆ O) (hO : IsOpen O)
    {Q : Opens (Vec d)} (hOQ : O ⊆ (Q : Set (Vec d)))
    (f : Vec d →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hfone : ∀ x ∈ O, f x = 1)
    (L : Vec d → PathLaw d)
    (hstart : ∀ x, (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1)
    (x : Vec d) (hx : x ∈ K) : 0 < killedMean L Q 2 f x := by
  obtain ⟨t, ht, hm⟩ := positive_survival (L x) hO x (hKO hx) (hstart x)
  exact lt_of_lt_of_le (mul_pos (mul_pos (by exact_mod_cast ht) (Real.exp_pos _))
    (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)))
    (killedMean_survival_lower (L x) hO hOQ f hf hfone t)

private theorem compact_lower {K : Set (Vec d)} (hK : IsCompact K)
    {v : Vec d → ℝ} (hv : Continuous v) (hp : ∀ x ∈ K, 0 < v x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, b ≤ v x := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1, zero_lt_one, by simp [h]⟩
  obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn h hv.continuousOn
  exact ⟨v x, hp x hx, fun _ hy => hm hy⟩

/-- At fixed viscosity the continuous killed representative is positive on the compact core. -/
theorem fixed_lower [NeZero d] {γ : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (s : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ)) {V : Vec d → PathLaw d}
    (hV : IsViscousPathFamily hg s ν V)
    {K O : Set (Vec d)} (hK : IsCompact K) (hKO : K ⊆ O) (hO : IsOpen O)
    (M : ℕ+) (hOQ : O ⊆ (triadicCube d M : Set (Vec d)))
    (f : Vec d →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hfone : ∀ x ∈ O, f x = 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, b ≤ killedMean V (triadicCube d M) 2 f x := by
  obtain ⟨W, hW, he⟩ := killedMean_represents hg s ν hV M (by norm_num : (0 : ℝ) ≤ 2) f
  have hp := mean_pos hKO hO hOQ f hf hfone V hV.1.choose_spec.2.2.1
  obtain ⟨b, hb, hl⟩ := compact_lower hK hW.1 fun x hx => (he x (hOQ (hKO hx))).symm ▸ hp x hx
  exact ⟨b, hb, fun x hx => (hl x hx).trans_eq (he x (hOQ (hKO hx)))⟩

/-- On the closed cube the killed potentials converge uniformly. The killed
occupation identity makes their continuous limit positive on the compact core. -/
theorem killedMean_uniform_lower [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A Acc : Set (ShellSequence d)}
    {hA : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hA L) (j : A)
    {ν : ℕ → Set.Ioi (0 : ℝ)} (hν : Tendsto (fun n => (ν n).1) atTop (𝓝 0))
    {K O : Set (Vec d)} (hK : IsCompact K) (hKO : K ⊆ O) (hO : IsOpen O)
    (M : ℕ+) (hOQ : O ⊆ (triadicCube d M : Set (Vec d)))
    (f : Vec d →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hfone : ∀ x ∈ O, f x = 1)
    (hs : tsupport (⇑f) ⊆ (triadicCube d M : Set (Vec d)))
    (hcc : isClosedCubeEvent hd hg P Acc) (hj : j.1 ∈ Acc)
    (hzero : zeroKilledResolventExistsUniqueStmt) (hid : killedIdentificationStmt)
    (hvis : ∀ s ν, IsViscousPathFamily hg s ν (Viscous.livePathLawFor hd hg s ν)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ x ∈ K,
      b ≤ killedMean (Viscous.livePathLawFor hd hg ⟨j.1, hA j.2⟩ (ν n)) (triadicCube d M) 2 f x := by
  let s : OmegaReg d γ := ⟨j.1, hA j.2⟩
  let lam : Ioi (0 : ℝ) := ⟨2, by norm_num⟩
  let g : C(Vec d, ℝ) := ⟨f, f.continuous⟩
  have hex : ∃! u, isZeroKilledResolvent hd hg s 0 (pow_pos zero_lt_three M.val) lam
      (Viscous.restrictCubeContinuous 0 ((3 : ℝ)^M.val) g) u := by
    let m : ℤ := M.val
    have hz : (0 : Vec d) ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) := by
      intro i
      exact ⟨0, by simp⟩
    let r₀ : ℝ := (3 : ℝ) ^ m
    have hs : r₀ = (3 : ℝ) ^ M.val := zpow_natCast _ _
    let f' := g.restrict (closure (openCube (0 : Vec d) r₀))
    let a : Ioi (0 : ℝ) := ⟨r₀, zpow_pos zero_lt_three m⟩
    let b : Ioi (0 : ℝ) := ⟨(3 : ℝ) ^ M.val, pow_pos zero_lt_three M.val⟩
    let S (r : Ioi (0 : ℝ)) := ∃! u,
      Interfaces.Gridselect.isZeroKilledResolvent hd hg s 0 r.2 lam
        (Viscous.restrictCubeContinuous 0 r.1 g) u
    have ha : S a := hzero hd hg P Acc hcc s hj m 0 hz lam f'
    have hab : a = b := Subtype.ext hs
    have hb : S b := (congrArg S hab).mp ha
    exact hb
  obtain ⟨u, hu, _⟩ := hex
  obtain ⟨hsel, hstart⟩ := selected_starts hd hg hL hvis
  have hp := mean_pos hKO hO hOQ f hf hfone (L j) (hstart j)
  have hpos (x : Vec d) (hx : x ∈ K) : 0 < u x := by
    rw [hid d hd γ hg A hA L hsel j x M (hOQ (hKO hx)) 2 (by norm_num) g
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))) u hu]
    exact hp x hx
  obtain ⟨b, hb, hl⟩ := compact_lower hK u.continuous hpos
  obtain ⟨_, load, hload, hlim, _⟩ := hu
  let : CompactSpace (closure (openCube (0 : Vec d) ((3 : ℝ)^M.val))) :=
    isCompact_iff_compactSpace.mp (Viscous.viscousCube_domain (0 : Vec d) _).isBoundedDomain.isBounded.isCompact_closure
  have ht := hlim.comp (show Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) from
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨hν, .of_forall fun i => (ν i).2⟩))
  refine ⟨b / 2, by positivity, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp ht _ (half_pos hb))] with i hi x hx
  let Q := triadicCube d M
  have hxQ := hOQ (hKO hx)
  let y : closure (Q : Set (Vec d)) := ⟨x, subset_closure hxQ⟩
  let U := killedIteratedResolventRep hd hg s 0 (pow_pos zero_lt_three M.val) (ν i) lam load []
  have hdist : dist (U y) (u x) < b / 2 :=
    (ContinuousMap.dist_apply_le_dist (f := U) (g := ⟨fun z => u z, u.continuous.comp continuous_subtype_val⟩) y).trans_lt hi
  have he : U y = killedMean (Viscous.livePathLawFor hd hg s (ν i)) Q 2 f x := by
    let r := (3 : ℝ) ^ M.val
    let q := openCube (0 : Vec d) r
    let g' : q →ᵇ ℝ := Viscous.restrictCubeContinuous 0 r g
    refine (KBridge.killedResolventRep_eq_occupation hd hg s (ν i) (hvis _ _) 0
      (pow_pos zero_lt_three M.val) lam.2.le g' load.1 hload load.2 hxQ).trans ?_
    unfold killedMean
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    unfold Viscous.cubeOccupation Viscous.occupationIntegral
    apply setIntegral_congr_fun (measurableSet_Ici.inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
    intro t ht
    have hm : w t.toNNReal ∈ q := ContinuousPath.mem_of_lt_exitTime _ w _ ht.2
    dsimp only
    rw [Viscous.extendCubeDatum_apply, dite_eq_left hm]
    rfl
  rw [← he]
  rw [Real.dist_eq] at hdist
  linarith [hl x hx, (abs_lt.mp hdist).1]

end

end SpontaneousStochasticity.Deductions.FellerEndpoint
