module

public import SpontaneousStochasticity.Deductions.InterfacesSelection
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.KBridge.Occupation
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Centered killed occupations and their limits -/

public section

namespace SpontaneousStochasticity.Deductions.Selection

open Filter Homogenization MarkovProcess MeasureTheory PathResults Resolvent Set TopologicalSpace Topology
open Interfaces.Gridselect SpontaneousStochasticity.Viscous
open scoped BoundedContinuousFunction Distributions Topology ZeroAtInfty

noncomputable section

variable {d : ℕ} {γ : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ}

/-- The filter of strictly positive viscosities approaching zero. -/
abbrev zeroViscosity := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))

theorem zeroViscosity_neBot : zeroViscosity.NeBot := Closed.closedCube_positiveViscosity_neBot

/-- A positive sequence with real limit zero tends to zero through positive viscosities. -/
theorem tendsto_zeroViscosity {ι : Type*} {l : Filter ι} {σ : ι → Ioi (0 : ℝ)}
    (hσ : Tendsto (fun n => (σ n).val) l (𝓝 0)) : Tendsto σ l zeroViscosity :=
  tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
    ⟨hσ, Eventually.of_forall fun n => (σ n).property⟩)

/-- The centered cubes suffice as the collection of cubes in Lemma 7.5. -/
theorem centered_cubes (d : ℕ) : cubeCollection (range (triadicCube d)) := by
  refine ⟨?_, fun M => mem_range_self M⟩
  rintro Q ⟨M, rfl⟩
  exact ⟨0, 3 ^ M.val, by positivity, rfl⟩

/-- The restriction of a smooth test serves as bounded data for the killed resolvent. -/
@[expose] def smoothDatum (M : ℕ+) (f : 𝓓(triadicCube d M, ℝ)) :
    openCube (0 : Vec d) ((3 : ℝ) ^ M.val) →ᵇ ℝ :=
  restrictCubeContinuous 0 (3 ^ M.val) ⟨⇑f, f.continuous⟩

private theorem extend_smoothDatum (M : ℕ+) (f : 𝓓(triadicCube d M, ℝ)) :
    extendCubeDatum (openCube 0 ((3 : ℝ) ^ M.val)) (smoothDatum M f) = ⇑f := by
  classical
  funext x
  rw [extendCubeDatum_apply]
  by_cases hx : x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ M.val)
  · rw [dite_eq_left hx]
    rfl
  · rw [dite_eq_right hx]
    exact (f.zero_on_compl hx).symm

/-- The smooth tests also belong to the space of continuous functions vanishing
at infinity on the open cube. -/
theorem smoothDatum_is_c0 (M : ℕ+) (f : 𝓓(triadicCube d M, ℝ)) :
    ∃ g : C₀(triadicCube d M, ℝ), g.toBCF = smoothDatum M f := by
  let Q : Set (Vec d) := triadicCube d M
  have hK : IsCompact ((Subtype.val : Q → Vec d) ⁻¹' tsupport (⇑f)) := by
    apply (IsInducing.isCompact_iff (f := (Subtype.val : Q → Vec d)) IsInducing.subtypeVal).mpr
    rw [image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using f.tsupport_subset)]
    exact f.hasCompactSupport
  have hzero : Tendsto (fun x : Q => f x.val) (cocompact Q) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hK.compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).symm
  refine ⟨⟨⟨fun x => f x.val, f.continuous.comp continuous_subtype_val⟩, hzero⟩, ?_⟩
  ext x
  rfl

/-- Proposition 7.8 supplies the Markov hypotheses of Lemma 7.5 at positive viscosity. -/
theorem viscous_markov (hv : viscousLawsStmt) (ν : Ioi (0 : ℝ)) :
    markovFamily (livePathLawFor hd hg j ν) := by
  obtain ⟨K, hM, _⟩ := ((hv.2 d hd γ hg ν).2 j).2
  exact ⟨hM.1, hM.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily hM⟩

private theorem occupation_zero {L : Family d} (hL : markovFamily L)
    {Q : Opens (Vec d)} (a : ℝ) (f : 𝓓(Q, ℝ)) {x : Vec d} (hx : x ∉ Q) :
    occupation L Q a f x = 0 := by
  have hm : MeasurableSet {w : ContinuousPath (Vec d) | w 0 = x} :=
    (isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const).measurableSet
  apply integral_eq_zero_of_ae
  filter_upwards [(mem_ae_iff_prob_eq_one hm).mpr (hL.2.1 x)] with w hw
  have hw' : w 0 ∉ Q := fun h => hx ((show w 0 = x from hw) ▸ h)
  have he : ContinuousPath.exitTime (Q : Set _) w = 0 :=
    nonpos_iff_eq_zero.mp (ContinuousPath.exitTime_le_of_notMem _ w 0 hw')
  simp [occupationIntegral, he]

/-- At positive viscosity the continuous zero extension of the Dirichlet solution
is the expected discounted occupation, including for boundary starts. -/
theorem occupation_eq_representative [NeZero d] (hv : viscousLawsStmt)
    (ν : Ioi (0 : ℝ)) (M : ℕ+) (lam : Ioi (0 : ℝ)) (f : 𝓓(triadicCube d M, ℝ)) :
    occupation (livePathLawFor hd hg j ν) (triadicCube d M) lam f =
      ⇑(viscousCubeRep hg j ν hd 0 (r := (3 : ℝ) ^ M.val) (by positivity)
        lam lam.property.le _ (measurable_extendCubeDatum _ _ (smoothDatum M f))
        (abs_extendCubeDatum_le_norm _ _ (smoothDatum M f))) := by
  funext x
  have hr : 0 < (3 : ℝ) ^ M.val := by positivity
  by_cases hx : x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ M.val)
  · rw [viscousCubeRep_eq_competitor_occupation hd
      ((hv.2 d hd γ hg ν).2 j).1 0 hr lam lam.property.le _ hx]
    unfold occupation cubeOccupation
    rw [extend_smoothDatum]
    rfl
  · rw [occupation_zero (viscous_markov hv ν) lam f hx]
    exact ((viscousCubeRep_spec hg j ν hd 0 hr lam lam.property.le _
      (measurable_extendCubeDatum _ _ (smoothDatum M f))
      (abs_extendCubeDatum_le_norm _ _ (smoothDatum M f))).1 x hx).symm

/-- A limiting smooth-test representative is continuous, vanishes off the cube
and is the uniform limit of the discounted occupations on its closure. -/
@[expose] def IsOccupationLimit (V : Ioi (0 : ℝ) → Family d) (Q : Opens (Vec d))
    (a : ℝ) (f : 𝓓(Q, ℝ)) (v : C(Vec d, ℝ)) : Prop :=
  (∀ x ∉ Q, v x = 0) ∧ TendstoUniformlyOn (fun ν => occupation (V ν) Q a f) (⇑v)
    zeroViscosity (closure (Q : Set (Vec d)))

/-- The single killed resolvent in Proposition 7.3 gives the uniform occupation
limit needed in Lemma 7.5. -/
theorem occupation_limit (hv : viscousLawsStmt) (M : ℕ+) (lam : Ioi (0 : ℝ))
    (f : 𝓓(triadicCube d M, ℝ)) (v : C(Vec d, ℝ))
    (h : isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) lam (smoothDatum M f) v) :
    IsOccupationLimit (livePathLawFor hd hg j) (triadicCube d M) lam f v := by
  obtain ⟨hz, load, hload, hlim, _⟩ := h
  let : NeZero d := ⟨by omega⟩
  refine ⟨hz, tendstoUniformlyOn_iff_restrict.mpr ?_⟩
  have hr : 0 < (3 : ℝ) ^ M.val := by positivity
  let : CompactSpace (closure (openCube (0 : Vec d) ((3 : ℝ) ^ M.val))) :=
    isCompact_iff_compactSpace.mp
      (killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isBoundedDomain.isBounded.isCompact_closure
  change Tendsto (fun ν => killedIteratedResolventRep hd hg j 0 hr ν lam load [])
    zeroViscosity (𝓝 (v.restrict (closure (openCube 0 ((3 : ℝ) ^ M.val))))) at hlim
  have he (ν : Ioi (0 : ℝ)) :
      (fun x : closure (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)) =>
        occupation (livePathLawFor hd hg j ν) (triadicCube d M) lam f x) =
        ⇑(killedIteratedResolventRep hd hg j 0 hr ν lam load []) := by
    funext x
    rw [occupation_eq_representative hv]
    exact KBridge.viscousCubeRep_eq_killedResolventRep hd hg j ν 0 hr lam.property.le _
      (measurable_extendCubeDatum _ _ (smoothDatum M f))
      (abs_extendCubeDatum_le_norm _ _ (smoothDatum M f)) load.1 hload load.2 x
  exact (tendstoUniformly_congr (Eventually.of_forall he)).mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim)

/-- Uniform convergence of the killed occupations determines the continuous
representative on the cube, and the zero extension determines it everywhere. -/
theorem occupation_limit_unique {V : Ioi (0 : ℝ) → Family d}
    {Q : Opens (Vec d)} {a : ℝ} {f : 𝓓(Q, ℝ)} {u v : C(Vec d, ℝ)}
    (hu : IsOccupationLimit V Q a f u) (hv : IsOccupationLimit V Q a f v) : u = v := by
  ext x
  by_cases hx : x ∈ Q
  · exact tendsto_nhds_unique' zeroViscosity_neBot (hu.2.tendsto_at (subset_closure hx))
      (hv.2.tendsto_at (subset_closure hx))
  · exact (hu.1 x hx).trans (hv.1 x hx).symm

/-- Choose one common system of smooth-test limits, independent of the sequence
of viscosities. -/
theorem exists_potentials
    (V : Ioi (0 : ℝ) → Family d)
    (h : ∀ M : ℕ+, ∀ a : ℝ, 0 < a → ∀ f : 𝓓(triadicCube d M, ℝ),
      ∃ v, IsOccupationLimit V (triadicCube d M) a f v) :
    ∃ U : Potentials d, ∀ Q ∈ range (triadicCube d), ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
      ∃ v, IsOccupationLimit V Q a f v ∧ (⇑v : Vec d → ℝ) = U Q a f := by
  classical
  have hQ (Q : Opens (Vec d)) (hQ : Q ∈ range (triadicCube d)) (a : ℝ)
      (ha : 0 < a) (f : 𝓓(Q, ℝ)) : ∃ v, IsOccupationLimit V Q a f v := by
    obtain ⟨M, rfl⟩ := hQ
    exact h M a ha f
  let U : Potentials d := fun Q a f =>
    if hQa : Q ∈ range (triadicCube d) ∧ 0 < a then
      (hQ Q hQa.1 a hQa.2 f).choose
    else 0
  refine ⟨U, fun Q hmem a ha f => ⟨(hQ Q hmem a ha f).choose,
    (hQ Q hmem a ha f).choose_spec, ?_⟩⟩
  have hQa : Q ∈ range (triadicCube d) ∧ 0 < a := ⟨hmem, ha⟩
  simp only [U, dite_eq_left hQa]

/-- Centered compact tests give the common limits used in Proposition 2.7. -/
theorem sample_potentials (hv : viscousLawsStmt) (hR : killedResolventsConverge hd hg j) :
    ∃ U : Potentials d, ∀ Q ∈ range (triadicCube d), ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
      ∃ v, IsOccupationLimit (livePathLawFor hd hg j) Q a f v ∧
        (⇑v : Vec d → ℝ) = U Q a f := by
  apply exists_potentials
  intro M a ha f
  obtain ⟨g, hg'⟩ := smoothDatum_is_c0 M f
  obtain ⟨v, h⟩ := hR M ⟨a, ha⟩ g
  rw [hg'] at h
  exact ⟨v, occupation_limit hv M ⟨a, ha⟩ f v h⟩

/-- The centered cube data satisfy the hypotheses of Lemma 7.5 for any tight
sequence of positive viscosities tending to zero. -/
theorem selection_data (hv : viscousLawsStmt) {σ : ℕ → Ioi (0 : ℝ)}
    (hσ : Tendsto σ atTop zeroViscosity) (U : Potentials d)
    (hU : ∀ Q ∈ range (triadicCube d), ∀ a : ℝ, 0 < a → ∀ f : 𝓓(Q, ℝ),
      ∃ v, IsOccupationLimit (livePathLawFor hd hg j) Q a f v ∧
        (⇑v : Vec d → ℝ) = U Q a f)
    (hT : ∀ K : Set (Vec d), IsCompact K →
      IsTightMeasureSet {μ | ∃ n, ∃ x ∈ K, μ = (livePathLawFor hd hg j (σ n) x).toMeasure}) :
    selectionData (range (triadicCube d)) (fun n => livePathLawFor hd hg j (σ n)) U := by
  refine ⟨centered_cubes d, fun n => viscous_markov hv (σ n), hT, ?_⟩
  rintro Q ⟨M, rfl⟩ a ha f
  obtain ⟨v, hvlim, he⟩ := hU _ (mem_range_self M) a ha f
  refine ⟨fun n => ?_, he ▸ hvlim.2.seq_tendstoUniformlyOn σ hσ⟩
  let : NeZero d := ⟨by omega⟩
  rw [occupation_eq_representative hv (σ n) M ⟨a, ha⟩ f]
  exact (ContinuousMap.continuous _).continuousOn

end

end SpontaneousStochasticity.Deductions.Selection
