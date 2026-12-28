module

public import SpontaneousStochasticity.Deductions.InterfacesSelection
public import SpontaneousStochasticity.Deductions.Occupation.Small
import SpontaneousStochasticity.Deductions.Occupation.Exhaust
import SpontaneousStochasticity.UniformRates.Completion.Viscous
import SpontaneousStochasticity.UniformRates.Completion.Distance
import SpontaneousStochasticity.Closed.EventSupport

/-! # Null occupation on the lattice operator event -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open SpontaneousStochasticity.PathResults UniformRates UniformRates.Completion
open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace
open Viscous LimitSelection Resolvent Interfaces.Gridselect Interfaces.Lpselect
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ} [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
  (j : OmegaReg d γ) (M : ℕ+)

local notation "Q" => triadicCube d M
local notation "r" => ((3 : ℝ) ^ M.val)
local notation "Y" => closure (Q : Set (Vec d))
local notation "F" => comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))

local notation "a" => (Subtype.mk (1 : ℝ) zero_lt_one : Ioi (0 : ℝ))

/-- Proposition 2.9(ii). Uniform approximation on the unit ball by the
compact positive-viscosity images makes the limiting image relatively compact. -/
theorem lattice_compact (hh : cubeHolderStmt) {p : ℝ} (hp : 0 < p)
    (h : cubeLimits hd hg j 0 (pow_pos zero_lt_three M.val) a p) :
    ∃ R : KilledBoundedLoad (Q : Set (Vec d)) → C(Y, ℝ),
      (∀ f, Tendsto (fun ν : Ioi (0 : ℝ) => killedIteratedResolventRep hd hg j 0
        (pow_pos zero_lt_three M.val) ν a f []) F (𝓝 (R f))) ∧
      IsCompact (closure (range (fun f : UnitLoad (Q : Set (Vec d)) => R f.1))) := by
  let : CompactSpace (closure (openCube (0 : Vec d) r)) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain (0 : Vec d) r).isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict (openCube (0 : Vec d) r)) :=
    (killed_openCube_domain (0 : Vec d) r).isFiniteMeasure_restrict_volume
  obtain ⟨R, T, K, hK, _, _, _, herr⟩ := h
  let A (ν : Ioi (0 : ℝ)) := viscous hd hg j 0 (pow_pos zero_lt_three M.val) ν a
  let B : Operators (openCube (0 : Vec d) r) := (R false, T false)
  have ht : Tendsto (fun ν : Ioi (0 : ℝ) => ν.val) F (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hz : Tendsto (fun ν : Ioi (0 : ℝ) => K * ν.1 ^ p) F (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (ht.rpow_const (Or.inr hp.le)).const_mul K
  have hdist (ν : Ioi (0 : ℝ)) (hν : ν.1 ≤ 1) : dist (A ν) B ≤ K * ν.1 ^ p := by
    refine dist_le_of_operatorDistance (A ν) B (mul_nonneg hK.le (Real.rpow_nonneg ν.2.le _)) ?_
    unfold A
    rw [onLoad_viscous, viscous_snd]
    exact herr false ν hν
  have hlim : Tendsto A F (𝓝 B) := by
    refine (Metric.tendsto_nhds (u := A)).mpr ?_
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),
      hz.eventually (gt_mem_nhds hε)] with ν hn he
    exact (hdist ν hn.le).trans_lt he
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (killed_openCube_domain (0 : Vec d) r).isBoundedDomain.isBounded.isCompact_closure
  refine ⟨onLoad B, ?_, ?_⟩
  · intro f
    have hu := (hlim.fst_nhds.eval_const (f.2.toLp f.1))
    exact hu.congr fun ν => congrFun
      (onLoad_viscous hd hg j 0 (pow_pos zero_lt_three M.val) ν a) f
  · apply compact_of_approx
    intro ε hε
    have : NeBot F := Closed.closedCube_positiveViscosity_neBot
    obtain ⟨ν, hn, he⟩ := ((ht.eventually (gt_mem_nhds zero_lt_one)).and
      (hz.eventually (gt_mem_nhds hε))).exists
    refine ⟨_, viscous_compact hg j (pow_pos zero_lt_three M.val) hd hh ν, ?_⟩
    rintro _ ⟨f, rfl⟩
    refine ⟨_, mem_range_self f, ?_⟩
    refine (dist_comm _ _).le.trans ((ContinuousMap.dist_le hε.le).mpr ?_)
    intro y
    rw [Real.dist_eq]
    apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    have hu := (le_self_add.trans (herr false ν hn.le)).trans (ENNReal.ofReal_le_ofReal he.le)
    refine le_trans ?_ hu
    refine le_iSup_of_le f ?_
    exact le_iSup_of_le y le_rfl

end

/-- Proposition 2.9(ii) for each selected sample with the two operator limits. -/
theorem nullAtLimit (hv : viscousLawsStmt) (ho : occupationMartingaleStmt)
    (hh : cubeHolderStmt) : nullAtLimitStmt := by
  intro d inst hd γ hg j p hp h L hL x Z hZ hz
  apply exhaust _ x Z _ hZ
  intro M hx
  have hc : cubeLimits hd hg j 0 (pow_pos zero_lt_three M.val) ⟨1, zero_lt_one⟩ p := by
    have H := h M (fun _ => 0) ⟨1, zero_lt_one⟩
    simp only [Int.cast_zero, mul_zero, zpow_natCast] at H
    exact H
  obtain ⟨R, ht, hcompact⟩ := lattice_compact hd hg j M hh hp hc
  have : NeBot (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))) :=
    Closed.closedCube_positiveViscosity_neBot
  obtain ⟨ν, hν⟩ := exists_seq_tendsto
    (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ)))
  exact null_from_compact hd hg j M hv ho hL (fun _ => ⟨_, ht _⟩)
    (fun f => R f.1) hcompact (fun f => ⟨ν, hν, (ht f.1).comp hν⟩) x hx Z hZ hz

end SpontaneousStochasticity.Deductions.Occupation
