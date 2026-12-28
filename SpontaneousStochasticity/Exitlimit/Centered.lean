module

public import SpontaneousStochasticity.Interfaces.Exitlimit
public import SpontaneousStochasticity.Statements.Defs.InviscidSpreadingLength
import SpontaneousStochasticity.Tight.GridSelection
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # The centered exit bound at dyadic viscosities and in the limit -/

public section

namespace SpontaneousStochasticity.Exitlimit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Exitlimit
open scoped ENNReal NNReal Topology

private theorem dyadic_tendsto_zero :
    Tendsto (fun l : ℕ+ => (Cellprob.cellDyadicViscosity l.val).1) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
      tendsto_PNat_val_atTop_atTop)

private theorem eventually_displacementMinScale_eq {cstar gamma : ℝ}
    (m : ℤ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᶠ l : ℕ+ in atTop,
      displacementMinScale (Cellprob.cellDyadicViscosity l.val).1 cstar gamma t m =
        inviscidExitExponent cstar gamma m t := by
  let b := inviscidExitExponent cstar gamma m t
  have hp : (0 : ℝ) < (3 : ℝ) ^ (2 * m) := by positivity
  have ht' : 0 < (t : ℝ) := ht
  have hzero : Tendsto (fun l : ℕ+ => (Cellprob.cellDyadicViscosity l.val).1 * ((t : ℝ) * b))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using dyadic_tendsto_zero.mul_const ((t : ℝ) * b)
  have hsmall := hzero.eventually_lt_const hp
  filter_upwards [hsmall] with l hl
  have hle : b ≤ (3 : ℝ) ^ (2 * m) /
      ((Cellprob.cellDyadicViscosity l.val).1 * (t : ℝ)) := by
    apply (le_div_iff₀ (mul_pos (Cellprob.cellDyadicViscosity l.val).2 ht')).2
    simpa only [mul_left_comm, mul_assoc, mul_comm] using hl.le
  have heq : (cstar⁻¹ * gamma) ^ (1 / 2 : ℝ) *
      (((3 : ℝ) ^ m) ^ (2 - gamma) / (t : ℝ)) ^ (1 - gamma)⁻¹ = b := by
    dsimp only [b, inviscidExitExponent]
    rw [← Real.sqrt_eq_rpow, ← div_eq_inv_mul, ← inv_div, Real.sqrt_inv,
      ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_comm (m : ℝ), one_div]
    rfl
  unfold displacementMinScale
  rw [heq, min_eq_right hle]

/-- The time-based exit exponent in units of the inviscid spreading length. -/
theorem inviscidExitExponent_eq_spreadingLength {gamma cstar : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (m : ℤ) {t : ℝ≥0} (ht : 0 < t) :
    inviscidExitExponent cstar gamma m t =
      (Real.sqrt (cstar / gamma)) ^ (gamma / (1 - gamma)) *
        (((3 : ℝ) ^ m) / inviscidSpreadingLength hg hcstar t) ^
          ((2 - gamma) / (1 - gamma)) := by
  let D := Real.sqrt (cstar / gamma)
  let r := (3 : ℝ) ^ m
  let q := (1 - gamma)⁻¹
  have hD : 0 < D := Real.sqrt_pos.2 (div_pos hcstar hg.1)
  have hr : 0 < r := by dsimp only [r]; positivity
  have ht' : 0 < (t : ℝ) := ht
  have hA : 2 - gamma ≠ 0 := by linarith only [hg.2]
  have hB : 1 - gamma ≠ 0 := by linarith only [hg.2]
  have hroot : (D * (t : ℝ)) ^ (1 / (2 - gamma) * ((2 - gamma) / (1 - gamma))) =
      (D * (t : ℝ)) ^ q := by
    congr 1
    dsimp only [q]
    field_simp
  have hpow : D ^ (gamma / (1 - gamma)) = D ^ q / D := by
    rw [← Real.rpow_sub_one hD.ne']
    congr 1
    dsimp only [q]
    field_simp
    ring
  unfold inviscidExitExponent inviscidSpreadingLength
  rw [one_div]
  change D⁻¹ * ((3 : ℝ) ^ ((2 - gamma) * (m : ℝ)) / (t : ℝ)) ^ q = _
  rw [mul_comm (2 - gamma), Real.rpow_intCast_mul (by norm_num : (0 : ℝ) ≤ 3)]
  change D⁻¹ * (r ^ (2 - gamma) / (t : ℝ)) ^ q =
    D ^ (gamma / (1 - gamma)) * (r / (D * (t : ℝ)) ^ (1 / (2 - gamma))) ^
      ((2 - gamma) / (1 - gamma))
  rw [Real.div_rpow (Real.rpow_nonneg hr.le _) ht'.le,
    Real.div_rpow hr.le (Real.rpow_nonneg (mul_nonneg hD.le ht'.le) _),
    ← Real.rpow_mul hr.le, ← Real.rpow_mul (mul_nonneg hD.le ht'.le),
    hroot, Real.mul_rpow hD.le ht'.le, hpow, div_eq_mul_inv (2 - gamma)]
  field_simp [hD.ne', (Real.rpow_pos_of_pos hD q).ne', (Real.rpow_pos_of_pos ht' q).ne']
  rw [div_eq_mul_inv (2 - gamma)]

private theorem centered_displacement_subset_exit {d : ℕ} (m : ℤ) (t : ℝ≥0)
    {x : Vec d} (hx : x ∈ openCube 0 ((3 : ℝ) ^ (m - 1))) :
    {w : ContinuousPath (Vec d) |
      ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - x)} ⊆
      {w | ContinuousPath.exitTime (openCube (0 : Vec d) ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} := by
  have hr : (3 : ℝ) ^ (m - 1) ≤ (3 : ℝ) ^ m :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hx' : x ∈ openCube 0 ((3 : ℝ) ^ m) := by
    intro i hi
    obtain ⟨hl, hu⟩ := hx i hi
    exact ⟨by linarith only [hl, hr], by linarith only [hu, hr]⟩
  rintro w ⟨s, hs, hdisp⟩
  have hout : w s ∉ openCube 0 ((3 : ℝ) ^ m) := by
    intro hw
    exact (not_lt_of_ge (Tight.tight_euclideanDist_le_cube_side (by positivity) hw hx')) hdisp
  exact (ContinuousPath.exitTime_le_of_notMem _ w s hout).trans (ENNReal.coe_le_coe.mpr hs)

private theorem isOpen_centered_displacement {d : ℕ} (x : Vec d) (r : ℝ) (t : ℝ≥0) :
    IsOpen {w : ContinuousPath (Vec d) | ∃ s : ℝ≥0, s ≤ t ∧ r < euclideanNorm (w s - x)} := by
  have hn : Continuous (euclideanNorm : Vec d → ℝ) := by
    rw [show (euclideanNorm : Vec d → ℝ) =
      fun v => ‖(HilbertVec.continuousLinearEquivVec d).symm v‖ from
        funext euclideanNorm_eq_norm_ofVec]
    exact (HilbertVec.continuousLinearEquivVec d).symm.continuous.norm
  rw [show {w : ContinuousPath (Vec d) | ∃ s : ℝ≥0, s ≤ t ∧ r < euclideanNorm (w s - x)} =
      ⋃ s : Iic t, {w | r < euclideanNorm (w s.val - x)} by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨s, hs, hw⟩ => ⟨⟨s, hs⟩, hw⟩, fun ⟨s, hw⟩ => ⟨s, s.2, hw⟩⟩]
  exact isOpen_iUnion fun s =>
    isOpen_lt continuous_const (hn.comp ((ContinuousPath.continuous_eval s.val).sub continuous_const))

/-- The good centered dyadic viscosities occur arbitrarily far out, simultaneously
for all inner starts and both signs. -/
theorem frequently_centered_dyadic_exit {d : ℕ} (hd : 2 ≤ d) {gamma cstar c : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {S : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞} {D : ℤ → ℕ+ → Set (ShellSequence d)}
    (hD : ∀ m l, Interfaces.Event.isCenteredExitEvent hd hg cstar c P m l (S m l) (D m l))
    {j : ShellSequence d} (hj : j ∈ ⋂ m : ℤ, ⋂ l : ℕ+, D m l)
    (hjreg : j ∈ OmegaReg d gamma) (m : ℤ) {t : ℝ≥0} (ht : 0 < t)
    (hb : Interfaces.Event.limitThresholdLiminf S m j <
      ENNReal.ofReal (inviscidExitExponent cstar gamma m t)) :
    let b := inviscidExitExponent cstar gamma m t
    ∃ᶠ l : ℕ+ in atTop,
      S m l j < ENNReal.ofReal b ∧
      displacementMinScale (Cellprob.cellDyadicViscosity l.val).1 cstar gamma t m = b ∧
      ∀ (negative : Bool) (x : Vec d), x ∈ openCube 0 ((3 : ℝ) ^ (m - 1)) →
        let sample : OmegaReg d gamma := ⟨j, hjreg⟩
        let signed := if negative then Gauge.negateOmegaReg sample else sample
        (Viscous.livePathLawFor hd hg signed (Cellprob.cellDyadicViscosity l.val) x).toMeasure
          {w | ContinuousPath.exitTime (openCube (0 : Vec d) ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
            ENNReal.ofReal (Real.exp (-c * b)) ∧
        (Viscous.livePathLawFor hd hg signed (Cellprob.cellDyadicViscosity l.val) x).toMeasure
          {w | ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - x)} ≤
            ENNReal.ofReal (Real.exp (-c * b)) := by
  have hf := frequently_lt_of_liminf_lt (u := fun l : ℕ+ => S m l j) (by isBoundedDefault) hb
  refine (hf.and_eventually (eventually_displacementMinScale_eq (cstar := cstar) (gamma := gamma) m ht)).mono ?_
  rintro l ⟨hl, heq⟩
  refine ⟨hl, heq, ?_⟩
  intro negative x hx
  obtain ⟨_, _, hreg, hexit⟩ := hD m l
  have hmem : j ∈ D m l := mem_iInter.mp (mem_iInter.mp hj m) l
  have hle : S m l j ≤ ENNReal.ofReal
      (displacementMinScale (Cellprob.cellDyadicViscosity l.val).1 cstar gamma t m) :=
    heq.symm ▸ hl.le
  have h := hexit ⟨j, hmem⟩ negative t ht hle x hx
  rw [heq] at h
  exact ⟨h, (measure_mono (centered_displacement_subset_exit m t hx)).trans h⟩

private theorem tendsto_centered_viscous_laws {d : ℕ} {gamma : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    {A : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P viscous A hAreg L) (j : A) (x : Vec d) :
    Tendsto (fun l : ℕ+ => viscous ⟨j.1, hAreg j.2⟩ (Cellprob.cellDyadicViscosity l.val) x)
      atTop (𝓝 (L j x)) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have hDist : Tendsto (fun l : ℕ+ => LevyProkhorov.ofMeasure
      (viscous ⟨j.1, hAreg j.2⟩ (Cellprob.cellDyadicViscosity l.val) x))
      atTop (𝓝 (LevyProkhorov.ofMeasure (L j x))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hL.2.2.2 j {x} isCompact_singleton ε hε
    filter_upwards [dyadic_tendsto_zero.eventually_lt_const hδ] with l hl
    exact h (Cellprob.cellDyadicViscosity l.val) hl x (mem_singleton x)
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hDist

/-- Centered exit bounds pass to the supplied inviscid family.
The inputs are the limit event and part (ii) of the selection statement. The
pointwise interface already supplies their needed consequences as event
containment and convergence on the given carrier. -/
theorem tailsIiiStmt_cond
    (_h_event : Interfaces.Event.limitEventStmt)
    (_h_selection : Interfaces.Event.selectionIiStmt) : tailsIiiStmt := by
  intro d hd cstar hcstar
  refine ⟨⟨1 / 32, by norm_num, le_rfl⟩, ?_⟩
  intro gamma hgamma P hP hg viscous hvisc A hAreg L hL delta Creg C0 ep c hc S D hD hAD j m t ht b hb x hx
    negative j'
  have hf := frequently_centered_dyadic_exit hd hg hD (hAD j.2) (hAreg j.2) m ht hb
  obtain ⟨ls, hls, hl⟩ := exists_seq_forall_of_frequently hf
  let G : Set (ContinuousPath (Vec d)) :=
    {w | ∃ s : ℝ≥0, s ≤ t ∧ Real.sqrt d * (3 : ℝ) ^ m < euclideanNorm (w s - x)}
  let Q : ℕ → PathLaw d :=
    fun n => viscous ⟨j'.1, hAreg j'.2⟩ (Cellprob.cellDyadicViscosity (ls n).val) x
  have hQ : Tendsto Q atTop (𝓝 (L j' x)) :=
    (tendsto_centered_viscous_laws hL j' x).comp hls
  have hbound (n : ℕ) : (Q n).toMeasure G ≤ ENNReal.ofReal (Real.exp (-c * b)) := by
    have he := Viscous.isViscousPathFamily_unique hd (hvisc ⟨j'.1, hAreg j'.2⟩ _)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg ⟨j'.1, hAreg j'.2⟩
        (Cellprob.cellDyadicViscosity (ls n).val))
    change (viscous ⟨j'.1, hAreg j'.2⟩ (Cellprob.cellDyadicViscosity (ls n).val) x).toMeasure G ≤ _
    rw [he]
    cases negative
    · exact ((hl n).2.2 false x hx).2
    · exact ((hl n).2.2 true x hx).2
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hQ
    (isOpen_centered_displacement x _ t)).trans ?_
  simpa only [liminf_const] using
    (liminf_le_liminf (Eventually.of_forall hbound) :
      liminf (fun n => (Q n).toMeasure G) atTop ≤
        liminf (fun _ : ℕ => ENNReal.ofReal (Real.exp (-c * b))) atTop)

end SpontaneousStochasticity.Exitlimit
