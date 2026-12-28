module

public import SpontaneousStochasticity.Deductions.Occupation.Limits
public import SpontaneousStochasticity.Deductions.Occupation.Regular
import SpontaneousStochasticity.Deductions.Occupation.Exhaust

/-! # Small open sets for the limiting killed laws -/

public section

namespace SpontaneousStochasticity.Deductions.Occupation

open SpontaneousStochasticity.PathResults UniformRates
open Filter Homogenization MarkovProcess MeasureTheory Set TopologicalSpace
open Viscous LimitSelection Resolvent Interfaces.Lpselect
open scoped BoundedContinuousFunction NNReal ENNReal Distributions Topology

noncomputable section

variable {d : ℕ} [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
  (j : OmegaReg d γ) (M : ℕ+)

local notation "Q" => triadicCube d M
local notation "r" => ((3 : ℝ) ^ M.val)
local notation "Y" => closure (Q : Set (Vec d))
local notation "F" => comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))

local notation "a" => (Subtype.mk (1 : ℝ) zero_lt_one : Ioi (0 : ℝ))

/-- Unit-discount positive-viscosity potentials on the closed cube. -/
@[expose] def imageAt (ν : Ioi (0 : ℝ)) (f : UnitLoad (Q : Set (Vec d))) : C(Y, ℝ) :=
  killedResolventRep hd hg j 0 (pow_pos zero_lt_three M.val) ν.2 zero_le_one f.1.1 f.1.2

omit [NeZero d] in
private theorem load_ae (f : C(Vec d, ℝ)) :
    (selectionCubeLoad 0 r (restrictCubeContinuous 0 r f)).1 =ᵐ[volume.restrict Q] ⇑f := by
  refine (selectionCubeLoad_ae _ _ _).trans ?_
  filter_upwards [ae_restrict_mem ((Q).isOpen.measurableSet)] with x hx
  rw [extendCubeDatum_apply, dite_eq_left hx]
  rfl

omit [NeZero d] in
private theorem unit_datum (f : C(Vec d, ℝ)) (hb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    eLpNorm (selectionCubeLoad 0 r (restrictCubeContinuous 0 r f)).1 ∞ (volume.restrict Q) ≤ 1 := by
  rw [eLpNorm_congr_ae (load_ae M f)]
  have hu := eLpNorm_le_of_ae_bound (p := ∞) (μ := volume.restrict (Q : Set (Vec d)))
    f.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2)
  norm_num at hu
  exact hu

/-- A limit of compact images which preserves mass bounds gives zero killed occupation. -/
theorem null_from_compact (hv : viscousLawsStmt) (ho : occupationMartingaleStmt)
    {L : Family d} (hL : isSelectedPathLaw hd hg j L)
    (hs : ∀ f : 𝓓(Q, ℝ), ∃ u : C(Y, ℝ),
      Tendsto (fun ν : Ioi (0 : ℝ) => killedIteratedResolventRep hd hg j 0
        (pow_pos zero_lt_three M.val) ν a
        (selectionCubeLoad 0 r (restrictCubeContinuous 0 r ⟨⇑f, f.continuous⟩)) []) F (𝓝 u))
    (R : UnitLoad (Q : Set (Vec d)) → C(Y, ℝ)) (hc : IsCompact (closure (range R)))
    (ht : ∀ f, ∃ ν : ℕ → Ioi (0 : ℝ), Tendsto ν atTop F ∧
      Tendsto (fun n => imageAt hd hg j M (ν n) f) atTop (𝓝 (R f)))
    (x : Vec d) (hx : x ∈ Q) (Z : Set (Vec d)) (hZ : MeasurableSet Z) (hz : volume Z = 0) :
    (∫⁻ w, ENNReal.ofReal (occupationIntegral Q 1 (Z.indicator (fun _ => 1)) w)
      ∂(L x).toMeasure) = 0 := by
  let : CompactSpace (closure (openCube (0 : Vec d) r)) := isCompact_iff_compactSpace.mp
    (killed_openCube_domain (0 : Vec d) r).isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict (openCube (0 : Vec d) r)) :=
    (killed_openCube_domain (0 : Vec d) r).isFiniteMeasure_restrict_volume
  let : CompactSpace Y := isCompact_iff_compactSpace.mp
    (killed_openCube_domain (0 : Vec d) r).isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict (Q : Set (Vec d))) :=
    (killed_openCube_domain (0 : Vec d) r).isFiniteMeasure_restrict_volume
  apply killed_null _ Q Z hZ hz
  intro ε he
  obtain ⟨δ, hd', hsmall⟩ := small_cube (Q).isOpen R hc he
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hd', ?_⟩
  intro U hU hsub hvol f _ htU hb
  let l : UnitLoad (Q : Set (Vec d)) :=
    ⟨selectionCubeLoad 0 r (restrictCubeContinuous 0 r f), unit_datum M f hb⟩
  have heq : l.1.1 =ᵐ[volume.restrict Q] ⇑f := load_ae M f
  have hf : ∀ᵐ y ∂volume.restrict Q, 0 ≤ l.1.1 y := heq.mono fun y hy => (hb y).1.trans hy.ge
  have hzero (y : Vec d) (hy : y ∉ U) : f y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy (htU h)
  have hz' : ∀ᵐ y ∂volume.restrict Q, y ∉ U → l.1.1 y = 0 :=
    heq.mono fun y hy h => hy.trans (hzero y h)
  obtain ⟨ν, hν, ht'⟩ := ht l
  have hmb := fun n => viscous_mass hd hg j (pow_pos zero_lt_three M.val) (ν n)
    l hf hU.measurableSet hsub hz'
  have hlim := (Pairing.pairingClosedMapToL2 (E := ℝ) (Q).isOpen.measurableSet).continuous
  have hbound := hsmall l ((le_of_tendsto
    (((hlim.tendsto (R l)).comp ht').norm.pow 2) (Eventually.of_forall hmb)).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans (ENNReal.toReal_ofReal hd'.le).le))
  have hzQ (y : Vec d) (hy : y ∉ Q) := hzero y (fun h => hy (hsub h))
  have hlaw := identify hd hg j M a hv ho hL hs x f hzQ hν
  let X : Y := ⟨x, subset_closure hx⟩
  have hvx := ((continuous_eval_const X).tendsto (R l)).comp ht'
  have hval : R l X = ∫ w, occupationIntegral Q 1 f w ∂(L x).toMeasure := by
    refine tendsto_nhds_unique (hvx.congr fun n => ?_) hlaw
    obtain ⟨v, hve, hrep⟩ := viscous_values hd hg j M a (ν n)
      ((hv.2 d hd γ hg (ν n)).2 j).1 f hzQ l.1 (selectionCubeLoad_ae _ _ _)
    exact (DFunLike.congr_fun hrep X).trans (hve x)
  rw [← hval]
  exact ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    ((R l).norm_coe_le_norm X))).trans hbound.le

end

end SpontaneousStochasticity.Deductions.Occupation
