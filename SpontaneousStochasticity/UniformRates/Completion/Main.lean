module

public import SpontaneousStochasticity.UniformRates.Interfaces.Closed
import SpontaneousStochasticity.UniformRates.Completion.Viscous
import Mathlib.Topology.Order.AtTopBotIxx

/-! # Operator limits on a closed cube in Proposition 7.3 -/

namespace SpontaneousStochasticity.UniformRates

open Homogenization MeasureTheory Resolvent Set Pairing Filter
open scoped ENNReal Topology

namespace Completion

/-- An ordered two-viscosity estimate in a complete space gives the same
estimate against the limit, at every viscosity in the interval. -/
private theorem limit_of_power_bound {E : Type*} [MetricSpace E] [CompleteSpace E]
    (F : Ioi (0 : ℝ) → E) {K p : ℝ} (hp : 0 < p)
    (h : ∀ μ ν : Ioi (0 : ℝ), μ ≤ ν → ν.1 ≤ 1 → dist (F μ) (F ν) ≤ K * ν.1 ^ p) :
    ∃ L, Tendsto F atBot (𝓝 L) ∧
      ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 → dist (F ν) L ≤ K * ν.1 ^ p := by
  have ht : Tendsto (fun ν : Ioi (0 : ℝ) => ν.1) atBot (𝓝 0) :=
    (tendsto_comp_coe_Ioi_atBot (f := id)).mpr nhdsWithin_le_nhds
  have hz : Tendsto (fun ν : Ioi (0 : ℝ) => K * ν.1 ^ p) atBot (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (ht.rpow_const (Or.inr hp.le)).const_mul K
  have hc : Cauchy (map F atBot) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    have hs := (ht.eventually (gt_mem_nhds zero_lt_one)).and (hz.eventually (gt_mem_nhds hε))
    refine ⟨_, image_mem_map hs, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩
    rcases le_total μ ν with hle | hle
    · exact (h μ ν hle hν.1.le).trans_lt hν.2
    · rw [dist_comm]
      exact (h ν μ hle hμ.1.le).trans_lt hμ.2
  obtain ⟨L, hL⟩ := cauchy_iff_exists_le_nhds.mp hc
  change Tendsto F atBot (𝓝 L) at hL
  refine ⟨L, hL, fun ν hν => ?_⟩
  rw [dist_comm]
  exact le_of_tendsto (hL.dist tendsto_const_nhds)
    ((eventually_le_atBot ν).mono fun μ hμ => h μ ν hμ hν)

section

variable {d : ℕ} [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Ioi (0 : ℝ))
    [CompactSpace (closure (openCube z r))] [IsFiniteMeasure (volume.restrict (openCube z r))]
    {L : Operators (openCube z r)}

private theorem limit_boundary
    (hL : Tendsto (fun ν => viscous hd hg j z hr ν lam) atBot (𝓝 L))
    (f : Lp ℝ ∞ (volume.restrict (openCube z r)))
    (x : closure (openCube z r)) (hx : x.1 ∉ openCube z r) :
    L.1 f x = 0 := by
  have ht := (hL.fst_nhds.eval_const f).eval_const x
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  exact Eventually.of_forall fun ν => viscous_boundary hd hg j z hr ν lam f x hx

private theorem limit_compatible
    (hL : Tendsto (fun ν => viscous hd hg j z hr ν lam) atBot (𝓝 L))
    (f : KilledBoundedLoad (openCube z r)) :
    L.2 f.1 =ᵐ[volume.restrict (openCube z r)]
      pairingClosedMapExtension (L.1 (f.2.toLp f.1)) := by
  have hm := (killed_openCube_domain z r).isOpen.measurableSet
  let J := pairingClosedMapToL2 (E := ℝ) hm
  have he : J (L.1 (f.2.toLp f.1)) = L.2 f.1 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((J.continuous.tendsto _).comp (hL.fst_nhds.eval_const (f.2.toLp f.1)))
      (hL.snd_nhds.eval_const f.1)
      (Eventually.of_forall fun ν => viscous_compatible hd hg j z hr ν lam f)
  rw [← he]
  exact coeFn_pairingClosedMapToL2 hm _

private theorem limit_adjoint
    (hL : Tendsto (fun ν => viscous hd hg j z hr ν lam) atBot (𝓝 L))
    {T : Operators (openCube z r)}
    (hT : Tendsto (fun ν => viscous hd hg (killedNegateSample j) z hr ν lam) atBot (𝓝 T))
    (f g : ScalarL2 (openCube z r)) :
    inner ℝ (L.2 f) g = inner ℝ f (T.2 g) :=
  tendsto_nhds_unique_of_eventuallyEq
    ((hL.snd_nhds.eval_const f).inner tendsto_const_nhds)
    (tendsto_const_nhds.inner (hT.snd_nhds.eval_const g))
    (Eventually.of_forall fun ν => viscous_adjoint hd hg j z hr ν lam f g)

end

end Completion

open Completion

/-- Proposition 7.3. On a fixed cube the two-viscosity estimate yields
compatible limits for both signs, with zero boundary values, adjointness
in L² and the same rate exponent. -/
public theorem completion : completionStmt := by
  intro d _ hd γ hg j z r hr lam p hp hc
  obtain ⟨K, hK, h⟩ := hc
  let Q := openCube z r
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict Q) :=
    (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  let w (b : Bool) := if b then killedNegateSample j else j
  let F (b : Bool) (ν : Ioi (0 : ℝ)) : Operators Q := viscous hd hg (w b) z hr ν lam
  have hb (b : Bool) (μ ν : Ioi (0 : ℝ)) (hle : μ ≤ ν) (hν : ν.1 ≤ 1) :
      dist (F b μ) (F b ν) ≤ K * ν.1 ^ p := by
    refine dist_le_of_operatorDistance _ _ (mul_nonneg hK.le (Real.rpow_nonneg ν.2.le _)) ?_
    unfold F
    rw [onLoad_viscous, onLoad_viscous, viscous_snd, viscous_snd]
    exact h b μ ν hle hν
  choose L hL hrate using fun b => limit_of_power_bound (F b) hp (hb b)
  refine ⟨fun b => (L b).1, fun b => (L b).2, 2 * K, by positivity, ?_, ?_, ?_, ?_⟩
  · exact fun b => limit_boundary hd hg (w b) z hr lam (hL b)
  · exact fun b => limit_compatible hd hg (w b) z hr lam (hL b)
  · exact limit_adjoint hd hg j z hr lam (hL false) (hL true)
  · intro b ν hν
    have he := operatorDistance_le_of_dist (F b ν) (L b)
      (mul_nonneg hK.le (Real.rpow_nonneg ν.2.le p)) (hrate b ν hν)
    unfold F at he
    rw [onLoad_viscous, viscous_snd, ← mul_assoc] at he
    exact he

end SpontaneousStochasticity.UniformRates
