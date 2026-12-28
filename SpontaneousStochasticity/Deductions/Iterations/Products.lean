module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.UniformRates.Completion.Viscous
import SpontaneousStochasticity.Strongrate.SampleBounds
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Finite products on the closed cube -/

public section

namespace SpontaneousStochasticity.Deductions.Iterations

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Pairing Filter
open DivergenceFormProcess.Form ZeroTraceSobolev UniformRates UniformRates.Completion
open Interfaces.Closed Interfaces.Smoothrate
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ} [NeZero d] {γ p : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ} {z : Vec d} {r : ℝ} {hr : 0 < r}

local notation "Time" => Ioi (0 : ℝ)
local notation "F₀" => comap (Subtype.val : Time → ℝ) (𝓝[>] (0 : ℝ))

theorem time_limit : Tendsto (Subtype.val : Time → ℝ) F₀ (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

theorem time_ne : NeBot F₀ := by
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨x, hx, hx'⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ t from ht).and self_mem_nhdsWithin).exists
  exact ⟨⟨x, hx'⟩, hx⟩

section
variable [CompactSpace (closure (openCube z r))]
  [IsFiniteMeasure (volume.restrict (openCube z r))]

/-- The two unit-ball bounds control the norm of the pair by homogeneity. -/
theorem pair_rate {lam : Time} (h : cubeLimits hd hg j z hr lam p) (b : Bool) :
    ∃ (A : Operators (openCube z r)) (K : ℝ), 0 < K ∧
      (∀ f, ∀ x : closure (openCube z r), x.1 ∉ openCube z r → A.1 f x = 0) ∧
      ∀ ν : Time, ν.1 ≤ 1 →
        dist (viscous hd hg (if b then killedNegateSample j else j) z hr ν lam) A ≤ K * ν.1 ^ p := by
  obtain ⟨R, T, K, hK, hb, _, _, hrate⟩ := h
  refine ⟨(R b, T b), K, hK, hb b, ?_⟩
  intro ν hν
  apply dist_le_of_operatorDistance _ _ (mul_nonneg hK.le (Real.rpow_nonneg ν.2.le _))
  rw [onLoad_viscous, viscous_snd]
  exact hrate b ν hν

theorem pair_tendsto {lam : Time} {A : Operators (openCube z r)} {K : ℝ}
    (hp : 0 < p) (h : ∀ ν : Time, ν.1 ≤ 1 → dist (viscous hd hg j z hr ν lam) A ≤ K * ν.1 ^ p) :
    Tendsto (fun ν => viscous hd hg j z hr ν lam) F₀ (𝓝 A) := by
  have ht := (time_limit.rpow_const (Or.inr hp.le)).const_mul K
  rw [Real.zero_rpow hp.ne', mul_zero] at ht
  refine (Metric.tendsto_nhds (a := A) (u := fun ν => viscous hd hg j z hr ν lam)).mpr fun ε hε => ?_
  filter_upwards [time_limit.eventually (ge_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds hε)] with ν hν hlt
  exact (h ν hν).trans_lt hlt

/-- Lemma 3.4 on the closed cube, by continuity from the open cube. -/
theorem contract (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ)
    (hr : 0 < r) (ν lam : Time) :
    ‖(viscous hd hg j z hr ν lam).1‖ ≤ lam.val⁻¹ := by
  let Q := openCube z r
  have hQ := (killed_openCube_domain z r).isOpen
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (inv_nonneg.mpr lam.2.le)
  intro f hf
  let g : KilledBoundedLoad Q := ⟨inclusion Q f, inclusion_memLp f⟩
  have he : g.2.toLp g.1 = f :=
    Lp.ext (g.2.coeFn_toLp.trans (inclusion_ae f))
  let v := onLoad (viscous hd hg j z hr ν lam) g
  change ‖(viscous hd hg j z hr ν lam).1 f‖ ≤ _
  rw [← he]
  have hb : ∀ᵐ x ∂volume.restrict Q, |pairingClosedMapExtension v x| ≤ lam.val⁻¹ := by
    have hu := Strongrate.strongrate_resolvent_abs_le hg j z r ν lam g
    have hv := ((killedResolventRep_spec hd hg j z hr ν.2 lam.2.le g.1 g.2 _).2 rfl).2
    unfold v
    rw [onLoad_viscous]
    filter_upwards [hu, hv, ae_restrict_mem hQ.measurableSet] with x hx hy hxQ
    rw [pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
    rw [hy (subset_closure hxQ)] at hx
    exact hx.trans_eq (by rw [show g.1 = inclusion Q f from rfl, inclusion_norm, hf,
      ENNReal.ofReal_one, ENNReal.toReal_one, mul_one])
  have hc := (continuousOn_pairingClosedMapExtension v).abs
  have heq : (fun x => min |pairingClosedMapExtension v x| lam.val⁻¹) =ᵐ[volume.restrict Q]
      fun x => |pairingClosedMapExtension v x| := hb.mono fun _ hx => min_eq_left hx
  have hm := hc.inf' (continuousOn_const (c := lam.val⁻¹))
  have ho := Measure.eqOn_open_of_ae_eq heq hQ (hm.mono subset_closure) (hc.mono subset_closure)
  apply (ContinuousMap.norm_le v (inv_nonneg.mpr lam.2.le)).mpr
  intro x
  have hx := min_eq_left_iff.mp (ho.of_subset_closure hm hc subset_closure Subset.rfl x.2)
  simpa only [pairingClosedMapExtension, dite_eq_left x.2, Real.norm_eq_abs] using hx
end

section
omit [NeZero d]
variable {Q : Set (Vec d)} [CompactSpace (closure Q)] [IsFiniteMeasure (volume.restrict Q)]

/-- Restrict a continuous function to the cube as a bounded load. -/
def restrictLoad (hQ : MeasurableSet Q) (v : C(closure Q, ℝ)) : KilledBoundedLoad Q :=
  ⟨pairingClosedMapToL2 hQ v, (MemLp.of_bound
    (memLp_pairingClosedMapExtension hQ v).aestronglyMeasurable ‖v‖ (by
      filter_upwards [ae_restrict_mem hQ] with x hx
      rw [pairingClosedMapExtension, dite_eq_left (subset_closure hx)]
      exact v.norm_coe_le_norm _)).ae_eq (coeFn_pairingClosedMapToL2 hQ v).symm⟩

theorem product_continuous (f : KilledBoundedLoad Q) (hQ : MeasurableSet Q)
    {g : Time → KilledBoundedLoad Q} {u : C(closure Q, ℝ)} {v : Time → C(closure Q, ℝ)}
    (ht : Tendsto v F₀ (𝓝 u))
    (ha : ∀ ν, (g ν).1 =ᵐ[volume.restrict Q] pairingClosedMapExtension (v ν)) :
    let w := killedLoadProduct f (restrictLoad hQ u)
    Tendsto (fun ν => (killedLoadProduct f (g ν)).2.toLp (killedLoadProduct f (g ν)).1)
      F₀ (𝓝 (w.2.toLp w.1)) := by
  intro w
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul ‖f.2.toLp f.1‖
  rw [mul_zero] at h
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro ν
  let a := killedLoadProduct f (g ν)
  rw [Lp.norm_toLp]
  change ‖a.2.toLp a.1 - w.2.toLp w.1‖ ≤ _
  rw [Lp.norm_def]
  apply Strongrate.strongrate_toReal_eLpNorm_top_le (Lp.memLp _).aestronglyMeasurable (by positivity)
  have hf : ∀ᵐ x ∂volume.restrict Q, |f.1 x| ≤ (eLpNorm f.1 ∞ (volume.restrict Q)).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f.1) (μ := volume.restrict Q)] with x hx
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono f.2.eLpNorm_ne_top
      (by rwa [eLpNorm_exponent_top f.2.aestronglyMeasurable])
  filter_upwards [Lp.coeFn_sub (a.2.toLp a.1) (w.2.toLp w.1), a.2.coeFn_toLp, w.2.coeFn_toLp,
    killedLoadMultiplier_ae f (g ν).1, killedLoadMultiplier_ae f (restrictLoad hQ u).1,
    ha ν, coeFn_pairingClosedMapToL2 hQ u, hf, ae_restrict_mem hQ]
    with x hx ha' hw hx₁ hx₂ hv hu hb hxQ
  rw [hx, Pi.sub_apply, ha', hw, show a.1 = killedLoadMultiplier f (g ν).1 from rfl,
    show w.1 = killedLoadMultiplier f (restrictLoad hQ u).1 from rfl, hx₁, hx₂, hv,
    show (restrictLoad hQ u).1 = pairingClosedMapToL2 hQ u from rfl, hu, ← mul_sub, abs_mul,
    pairingClosedMapExtension, pairingClosedMapExtension, dite_eq_left (subset_closure hxQ),
    dite_eq_left (subset_closure hxQ)]
  exact mul_le_mul hb ((v ν - u).norm_coe_le_norm ⟨x, subset_closure hxQ⟩) (abs_nonneg _) ENNReal.toReal_nonneg
end

/-- Apply the operator limit to the fixed limiting datum, then pay the
difference in the datum by the positive-viscosity contraction. -/
theorem one_factor (hp : 0 < p) (b : Bool) {lam : Time}
    (h : cubeLimits hd hg j z hr lam p) [CompactSpace (closure (openCube z r))]
    (g : Time → KilledBoundedLoad (openCube z r)) (f : KilledBoundedLoad (openCube z r))
    (hf : Tendsto (fun ν => (g ν).2.toLp (g ν).1) F₀ (𝓝 (f.2.toLp f.1))) :
    ∃ u : C(closure (openCube z r), ℝ),
      Tendsto (fun ν : Time => killedResolventRep hd hg (if b then killedNegateSample j else j)
        z hr ν.2 lam.2.le (g ν).1 (g ν).2) F₀ (𝓝 u) ∧
      ∀ x : closure (openCube z r), x.1 ∉ openCube z r → u x = 0 := by
  let := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  obtain ⟨A, K, _, hb, he⟩ := pair_rate h b
  let w := if b then killedNegateSample j else j
  let V (ν : Time) := viscous hd hg w z hr ν lam
  have ht : Tendsto V F₀ (𝓝 A) := pair_tendsto hp he
  refine ⟨onLoad A f, ?_, hb _⟩
  have hfixed : Tendsto (fun ν => onLoad (V ν) f) F₀ (𝓝 (onLoad A f)) :=
    ((continuous_fst.clm_apply (continuous_const (y := f.2.toLp f.1))).tendsto A).comp ht
  suffices hh : Tendsto (fun ν => killedResolventRep hd hg w z hr ν.2 lam.2.le
      (g ν).1 (g ν).2 - onLoad (V ν) f) F₀ (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using hh.add hfixed
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdiff := (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul lam.val⁻¹
  rw [mul_zero] at hdiff
  apply squeeze_zero (fun _ => norm_nonneg _) _ hdiff
  intro ν
  have hc := (V ν).1.le_of_opNorm_le (contract hd hg w hr ν lam (z := z))
    ((g ν).2.toLp (g ν).1 - f.2.toLp f.1)
  rw [map_sub] at hc
  have hv := congrFun (onLoad_viscous hd hg w z hr ν lam) (g ν)
  change ‖killedResolventRep hd hg w z hr ν.2 lam.2.le (g ν).1 (g ν).2 - onLoad (V ν) f‖ ≤ _
  rw [← hv]
  exact hc

/-- Finite products converge from the innermost discount outwards. -/
theorem finite_limit (hp : 0 < p) (h : ∀ lam, cubeLimits hd hg j z hr lam p)
    (b : Bool) (lam : Time) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Time × KilledBoundedLoad (openCube z r))) :
    ∃ u, isClosedCubeIterateLimit hd hg j b z hr lam f tail u := by
  let : CompactSpace (closure (openCube z r)) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
  let := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  induction tail generalizing lam f with
  | nil =>
    simpa only [isClosedCubeIterateLimit, killedIteratedResolventRep, killedIteratedLoad] using
      one_factor hp b (h lam) (fun _ => f) f tendsto_const_nhds
  | cons a tail ih =>
    obtain ⟨l, g⟩ := a
    obtain ⟨u, hu, _⟩ := ih l g
    let w := if b then killedNegateSample j else j
    let G (ν : Time) := killedBoundedResolvent hg w z r ν l (killedIteratedLoad hg w z r ν g tail)
    have hm := (killed_openCube_domain z r).isOpen.measurableSet
    have ha (ν : Time) : (G ν).1 =ᵐ[volume.restrict (openCube z r)]
        pairingClosedMapExtension (killedIteratedResolventRep hd hg w z hr ν l g tail) := by
      filter_upwards [(killedIteratedResolventRep_spec hd hg w z hr ν l g tail).2,
        ae_restrict_mem hm] with x hx hxQ
      rw [pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
      exact hx _
    have ht := product_continuous f hm hu ha
    simpa only [isClosedCubeIterateLimit, killedIteratedResolventRep, killedIteratedLoad, G, w] using
      one_factor hp b (h lam) (fun ν => killedLoadProduct f (G ν))
        (killedLoadProduct f (restrictLoad hm u)) ht

/-- Proposition 7.3 gives convergence of all finite iterates on the original event. -/
theorem iterates : iteratesStmt := by
  intro d _ hd γ hg p hp P E hm hP hs h
  refine ⟨hm, hP, hs, ?_⟩
  intro j hj M n k z r Q lam discounts f data _ _ b
  have := time_ne
  obtain ⟨u, hu⟩ := finite_limit hp (h j hj M n) b lam f (List.ofFn fun i => (discounts i, data i))
  exact ⟨u, hu, fun _ hv => tendsto_nhds_unique hv.1 hu.1⟩
