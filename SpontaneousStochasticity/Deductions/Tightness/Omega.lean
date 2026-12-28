module

public import SpontaneousStochasticity.Deductions.Tightness.Combine
import SpontaneousStochasticity.Deductions.Tightness.OmegaDecay
import SpontaneousStochasticity.PathResults.ExitGrid.Paths
import SpontaneousStochasticity.Tight.Event
import SpontaneousStochasticity.Tight.TimeGrid

/-! # The prescribed event for compact-start tightness -/

public section

namespace SpontaneousStochasticity.Deductions.Tightness

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Viscous
open Interfaces.Tight
open SpontaneousStochasticity.Classical (pathModulus)
open scoped ENNReal NNReal Topology

private theorem finite_cutoff {X : Type*} {Z : Set X} (hZ : Z.Finite)
    {p : X → ℝ → Prop} (hp : ∀ z ∈ Z, ∃ b : ℝ, 0 < b ∧ ∀ a ≤ b, p z a) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ Z, ∀ a ≤ b, p z a := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert z Z hz hZ ih =>
    obtain ⟨b, hb, h⟩ := hp z (mem_insert _ _)
    obtain ⟨b', hb', h'⟩ := ih (fun y hy => hp y (mem_insert_of_mem _ hy))
    refine ⟨min b b', lt_min hb hb', fun y hy a ha => ?_⟩
    rcases mem_insert_iff.mp hy with rfl | hy
    · exact h a (ha.trans (min_le_left _ _))
    · exact h' y hy a (ha.trans (min_le_right _ _))

variable {d : ℕ} {γ c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1 / 32}
  {P : ProbabilityMeasure (ShellSequence d)} {A : ExitEvents d}

private theorem single_cube_exit {m n : ℤ} {z : Vec d} {j : OmegaReg d γ} (neg : Bool)
    (h : isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (hj : j.1 ∈ A m n z) (t : ℝ≥0) (ht : 0 < t) :
    ∃ b : ℝ, 0 < b ∧ ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b →
      ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
        (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j) ν x).toMeasure
          {w | ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
            ENNReal.ofReal (Real.exp (tightnessDiscount γ n * (t : ℝ) - c * (3 : ℝ) ^ (m - n))) := by
  obtain ⟨_, _, _, he⟩ := h
  obtain ⟨b, hb, _, hprob⟩ := (he ⟨j.1, hj⟩).1
  exact ⟨b, hb, fun ν hν x hx => hprob neg x (subset_closure hx) ν hν t ht⟩

private theorem finite_grid_exits {j : OmegaReg d γ} (neg : Bool)
    {m n R : ℤ} (hgap : (d : ℤ) + 3 ≤ m - n)
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (hj : ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩
        openCube 0 ((3 : ℝ) ^ (R + 1)), j.1 ∈ A m n z)
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ b : ℝ, 0 < b ∧ ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ (R + 1)),
        ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
          (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j) ν x).toMeasure
            {w | ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
              ENNReal.ofReal (Real.exp (tightnessDiscount γ n * (t : ℝ) - c * (3 : ℝ) ^ (m - n))) := by
  let Z := triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ (R + 1))
  let p (z : Vec d) (a : ℝ) : Prop :=
    ∀ ν : Ioi (0 : ℝ), ν.1 ≤ a → ∀ x ∈ openCube z ((3 : ℝ) ^ (m - 1)),
      (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j) ν x).toMeasure
        {w | ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ m)) w ≤ (t : ℝ≥0∞)} ≤
          ENNReal.ofReal (Real.exp (tightnessDiscount γ n * (t : ℝ) - c * (3 : ℝ) ^ (m - n)))
  have hZ : Z.Finite := SpontaneousStochasticity.Tight.tight_lattice_inter_cube_finite (by positivity) _
  have hp : ∀ z ∈ Z, ∃ b : ℝ, 0 < b ∧ ∀ a ≤ b, p z a := by
    intro z hz
    obtain ⟨b, hb, he⟩ := single_cube_exit neg (hA m n hgap z hz.1) (hj z hz) t ht
    exact ⟨b, hb, fun a ha ν hν => he ν (hν.trans ha)⟩
  obtain ⟨b, hb, h⟩ := finite_cutoff hZ hp
  exact ⟨b, hb, fun ν hν z hz => h z hz b le_rfl ν hν⟩

/-- Choose a containing cube at a scale where the prescribed large-scale
exit event holds and its failure probability is sufficiently small. -/
theorem containment_on_omega {cc : Set (ShellSequence d)} {j : OmegaReg d γ}
    (hj : j.1 ∈ omegaTight cc A) (hc : 0 < c)
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (neg : Bool) {K : Set (Vec d)} (hK : IsCompact K) (T : ℝ≥0) (hT : 0 < T)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b → ∀ x ∈ K,
      (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j) ν x).toMeasure
        {w | ContinuousPath.exitTime (openCube 0 ((3 : ℝ) ^ (R : ℤ))) w ≤ (T : ℝ≥0∞)} ≤ ε := by
  have hlarge : ∀ᶠ R : ℕ in atTop, (d : ℤ) + 3 ≤ (R : ℤ) ∧ j.1 ∈ A R 0 0 :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hj.1.2
  have herr := (containment_error_tendsto_zero (γ := γ) hc T).eventually_lt_const hε
  obtain ⟨R, ⟨hgap, hmem⟩, hK', hε'⟩ :=
    (hlarge.and ((ExitGrid.compact_inclusion hK).and herr)).exists
  have hz : (0 : Vec d) ∈ triadicLattice ((3 : ℝ) ^ ((R : ℤ) - 2)) :=
    fun _ => ⟨0, by simp⟩
  obtain ⟨b, hb, h⟩ := single_cube_exit neg (hA R 0 (by omega) 0 hz) hmem T hT
  exact ⟨R, b, hb, fun ν hν x hx => (h ν hν x (hK' hx)).trans (by
    simpa only [sub_zero, zpow_natCast] using hε'.le)⟩

/-- Fix the small spatial scale and then choose a gap that succeeds at
every lattice center inside the containing cube. -/
theorem rapid_exits_on_omega {cc : Set (ShellSequence d)} {j : OmegaReg d γ}
    (hj : j.1 ∈ omegaTight cc A) (hc : 0 < c)
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (neg : Bool) (R N : ℕ) (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∃ p : ℝ≥0∞,
      ENNReal.ofReal ((T : ℝ) / (δ : ℝ) + 1) * p ≤ ε ∧
      ∃ b : ℝ, 0 < b ∧ ∀ ν : Ioi (0 : ℝ), ν.1 ≤ b →
        ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (-(N : ℤ) - 2)) ∩
            openCube 0 ((3 : ℝ) ^ ((R : ℤ) + 1)),
          ∀ x ∈ openCube z ((3 : ℝ) ^ (-(N : ℤ) - 1)),
            (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j) ν x).toMeasure
              {w | ContinuousPath.exitTime (openCube z ((3 : ℝ) ^ (-(N : ℤ)))) w ≤
                ((2 * δ : ℝ≥0) : ℝ≥0∞)} ≤ p := by
  have hsmall := hj.2 (-(N : ℤ)) ⟨R + 1, by omega⟩
  have hsmall' := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hsmall
  have he := (local_error_tendsto_zero hg hc N T).eventually_lt_const hε
  obtain ⟨q, ⟨hq, hqmem⟩, heq⟩ := (hsmall'.and he).exists
  let δ := (gridTime γ c N q).toNNReal
  have hδ : 0 < δ := Real.toNNReal_pos.mpr (mesh_pos γ hc N q)
  let p := ENNReal.ofReal (Real.exp (-(c * (3 : ℝ) ^ q / 2)))
  have hp : ENNReal.ofReal ((T : ℝ) / (δ : ℝ) + 1) * p ≤ ε := by
    change ENNReal.ofReal ((T : ℝ) / ((gridTime γ c N q).toNNReal : ℝ) + 1) * p ≤ ε
    rw [Real.coe_toNNReal _ (mesh_pos γ hc N q).le]
    exact heq.le
  have hgap : (d : ℤ) + 3 ≤ -(N : ℤ) - (-(N : ℤ) - q) := by omega
  have hmem : ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (-(N : ℤ) - 2)) ∩
      openCube 0 ((3 : ℝ) ^ ((R : ℤ) + 1)), j.1 ∈ A (-(N : ℤ)) (-(N : ℤ) - q) z := by
    change ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (-(N : ℤ) - 2)) ∩
      openCube 0 ((3 : ℝ) ^ ((R + 1 : ℕ) : ℤ)),
        j.1 ∈ A (-(N : ℤ)) (-(N : ℤ) - q) z at hqmem
    simpa only [Nat.cast_add, Nat.cast_one] using hqmem
  obtain ⟨b, hb, h⟩ := finite_grid_exits neg hgap hA hmem (2 * δ) (by positivity)
  refine ⟨δ, hδ, p, hp, b, hb, fun ν hν z hz x hx => ?_⟩
  have hh := h ν hν z hz x hx
  rwa [show -(N : ℤ) - (-(N : ℤ) - q) = (q : ℤ) by omega, mesh_exponent γ hc N q] at hh

/-- The containment and rapid exit estimates on the prescribed event give
small-viscosity modulus bounds through the deterministic-time mesh. -/
theorem small_modulus_on_omega (hv : viscousLawsStmt) {cc : Set (ShellSequence d)}
    {j : OmegaReg d γ} (hj : j.1 ∈ omegaTight cc A) (hc : 0 < c)
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (neg : Bool) :
    SmallModulus (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j)) := by
  intro K hK T hT η hη ε hε
  have hε' : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨R, a, ha, hstay⟩ := containment_on_omega hj hc hA neg hK T hT hε'
  obtain ⟨N, hN⟩ := ((grid_diameter_tendsto_zero d).eventually_lt_const hη).exists
  obtain ⟨δ, hδ, p, hp, b, hb, hrapid⟩ := rapid_exits_on_omega hj hc hA neg R N T hε'
  refine ⟨min a b, lt_min ha hb, δ, hδ, fun ν hν x hx => ?_⟩
  let j' := if neg then Gauge.negateOmegaReg j else j
  obtain ⟨M, hM, _⟩ := (hv.2 d hd γ hg ν).2 j' |>.2
  have h := SpontaneousStochasticity.Tight.tight_time_grid_bound hM x (-(N : ℤ)) R
    (by omega) hδ hN (hstay ν (hν.trans (min_le_left _ _)) x hx)
    (hrapid ν (hν.trans (min_le_right _ _)))
  exact h.trans ((add_le_add_right hp _).trans_eq (ENNReal.add_halves ε))

/-- The compact-start tightness assertion on the prescribed full exit event,
by the same time-grid estimate and compactness at positive viscosity. -/
theorem tightnessOnOmegaTight (hv : viscousLawsStmt) : tightnessOnOmegaTightStmt := by
  intro d hd γ hg P cc _ c hc A hA j hj neg
  exact tight_of_small_modulus hv hd hg _ (small_modulus_on_omega hv hj hc hA neg)

end SpontaneousStochasticity.Deductions.Tightness
