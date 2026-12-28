module

public import SpontaneousStochasticity.Interfaces.Tight
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # The common probability-one event for tightness -/

public section

namespace SpontaneousStochasticity.Tight

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MeasureTheory Set
open Interfaces.Tight
open scoped ENNReal

/-- Only finitely many centers of a positive-spacing lattice lie in a bounded cube. -/
theorem tight_lattice_inter_cube_finite {d : ℕ} {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (triadicLattice s ∩ openCube (0 : Vec d) r).Finite := by
  let a : ℤ := ⌊-(r / 2) / s⌋
  let b : ℤ := ⌈(r / 2) / s⌉
  let T : Set ℝ := (fun n : ℤ => s * (n : ℝ)) '' Icc a b
  have hT : T.Finite := (finite_Icc a b).image _
  apply (Finite.pi (fun _ : Fin d => hT)).subset
  intro z hz i hi
  obtain ⟨n, hn⟩ := hz.1 i
  have hzi : -(r / 2) < z i ∧ z i < r / 2 := by
    simpa only [mem_Ioo, Pi.zero_apply, zero_sub, zero_add] using hz.2 i hi
  rw [hn] at hzi
  have hlow : -(r / 2) / s < (n : ℝ) := (div_lt_iff₀ hs).2 (by linarith only [hzi.1])
  have hhigh : (n : ℝ) < (r / 2) / s := (lt_div_iff₀ hs).2 (by linarith only [hzi.2])
  refine ⟨n, ⟨?_, ?_⟩, hn.symm⟩
  · exact_mod_cast (Int.floor_le (-(r / 2) / s)).trans hlow.le
  · exact_mod_cast hhigh.le.trans (Int.le_ceil ((r / 2) / s))

private theorem eventually_int_tail_iff (a : ℤ) (p : ℤ → Prop) :
    (∀ᶠ k in atTop, p k) ↔ ∀ᶠ n : ℕ in atTop, p (a + (n : ℤ)) := by
  rw [eventually_atTop, eventually_atTop]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k - a).toNat, fun n hn => hk _ ?_⟩
    omega
  · rintro ⟨n, hn⟩
    refine ⟨a + (n : ℤ), fun k hk => ?_⟩
    have h := hn (k - a).toNat (by omega)
    rwa [show a + ((k - a).toNat : ℤ) = k by omega] at h

private theorem eventually_int_tail_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : ℤ) (E : ℤ → Set Ω) (hE : ∀ k ≥ a, MeasurableSet (E k))
    {c : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (htail : ∀ k ≥ a, μ (E k)ᶜ ≤ ENNReal.ofReal (Real.exp (-c * (3 : ℝ) ^ k))) :
    MeasurableSet {j | ∀ᶠ k in atTop, a ≤ k ∧ j ∈ E k} ∧
      ∀ᵐ j ∂μ, ∀ᶠ k in atTop, a ≤ k ∧ j ∈ E k := by
  let F (n : ℕ) := E (a + (n : ℤ))
  have hEq (j : Ω) : (∀ᶠ k in atTop, a ≤ k ∧ j ∈ E k) ↔
      ∀ᶠ n : ℕ in atTop, j ∈ F n := by
    rw [eventually_int_tail_iff a]
    exact eventually_congr (Eventually.of_forall fun n => and_iff_right (by omega))
  constructor
  · rw [show {j | ∀ᶠ k in atTop, a ≤ k ∧ j ∈ E k} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, F n by
      ext j
      simp only [mem_ofPred_eq, hEq, eventually_atTop, mem_iUnion, mem_iInter]]
    exact MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => hE _ (by omega)
  · let q := ENNReal.ofReal (Real.exp (-c))
    have hq : q < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    have hsum : (∑' n : ℕ, μ (F n)ᶜ) ≠ ∞ := by
      apply ne_top_of_le_ne_top (tsum_geometric_lt_top.mpr hq).ne
      refine ENNReal.tsum_le_tsum fun n => (htail _ (by omega)).trans ?_
      have hn : (n : ℝ) ≤ (3 : ℝ) ^ (a + (n : ℤ)) := by
        calc
          _ ≤ (3 : ℝ) ^ n := by
            exact_mod_cast (show n ≤ (3 : ℕ) ^ n from
              (by
                induction n with
                | zero => simp
                | succ n ih =>
                  rw [pow_succ]
                  have hp : 0 < (3 : ℕ) ^ n := by positivity
                  omega))
          _ ≤ _ := by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [show q ^ n = ENNReal.ofReal (Real.exp (-c * n)) by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (n : ℝ)]]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hc.le)))
    filter_upwards [ae_eventually_notMem hsum] with j hj
    exact (hEq j).mpr (hj.mono fun _ h => not_not.mp h)

/-- The countable event in §7.4 is measurable and has probability one. -/
theorem omegaTightStmt_cond : omegaTightStmt := by
  intro d P cc hcc hccone c hc A hA
  let a : ℤ := (d : ℤ) + 3
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hlarge := eventually_int_tail_event P.toMeasure a (fun k => A k 0 0)
    (fun k hk => (hA k 0 (by omega) 0 (fun _ => ⟨0, by simp⟩)).1)
    hc ha (fun k hk => by
      simpa only [sub_zero] using (hA k 0 (by omega) 0 (fun _ => ⟨0, by simp⟩)).2)
  let Z (m : ℤ) (R : ℕ+) :=
    triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) ∩ openCube 0 ((3 : ℝ) ^ (R.val : ℤ))
  have hgrid (m : ℤ) (R : ℕ+) :
      MeasurableSet {j | ∀ᶠ k in atTop, a ≤ k ∧ ∀ z ∈ Z m R, j ∈ A m (m - k) z} ∧
        ∀ᵐ j ∂P.toMeasure, ∀ᶠ k in atTop, a ≤ k ∧ ∀ z ∈ Z m R, j ∈ A m (m - k) z := by
    classical
    let : Fintype (Z m R) := (tight_lattice_inter_cube_finite (by positivity)
      ((3 : ℝ) ^ (R.val : ℤ))).fintype
    have hcenter (z : Z m R) := eventually_int_tail_event P.toMeasure a
      (fun k => A m (m - k) z)
      (fun k hk => (hA m (m - k) (by omega) z z.2.1).1)
      hc ha (fun k hk => by
        simpa only [sub_sub_cancel] using (hA m (m - k) (by omega) z z.2.1).2)
    have hEq (j : ShellSequence d) :
        (∀ᶠ k in atTop, a ≤ k ∧ ∀ z ∈ Z m R, j ∈ A m (m - k) z) ↔
          ∀ z : Z m R, ∀ᶠ k in atTop, a ≤ k ∧ j ∈ A m (m - k) z := by
      constructor
      · intro h z
        exact h.mono fun _ hk => ⟨hk.1, hk.2 z z.2⟩
      · intro h
        have h' := (Filter.eventually_all.mpr h :
          ∀ᶠ k : ℤ in atTop, ∀ z : Z m R, a ≤ k ∧ j ∈ A m (m - k) z)
        filter_upwards [eventually_ge_atTop a, h'] with k hk hz
        exact ⟨hk, fun z hz' => (hz ⟨z, hz'⟩).2⟩
    constructor
    · rw [show {j | ∀ᶠ k in atTop, a ≤ k ∧ ∀ z ∈ Z m R, j ∈ A m (m - k) z} =
          ⋂ z : Z m R, {j | ∀ᶠ k in atTop, a ≤ k ∧ j ∈ A m (m - k) z} by
        ext j
        simp only [mem_ofPred_eq, hEq, mem_iInter]]
      exact MeasurableSet.iInter fun z => (hcenter z).1
    · exact (ae_all_iff.mpr fun z => (hcenter z).2).mono fun j => (hEq j).mpr
  have hMeas : MeasurableSet (omegaTight cc A) := by
    unfold omegaTight
    apply (hcc.inter hlarge.1).inter
    rw [show {j | ∀ m R, ∀ᶠ k in atTop, a ≤ k ∧ ∀ z ∈ Z m R, j ∈ A m (m - k) z} =
        ⋂ m, ⋂ R, {j | ∀ᶠ k in atTop, a ≤ k ∧ ∀ z ∈ Z m R, j ∈ A m (m - k) z} by
      ext j
      simp only [mem_ofPred_eq, mem_iInter]]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun R => (hgrid m R).1
  refine ⟨hMeas, (mem_ae_iff_prob_eq_one hMeas).mp ?_⟩
  have hccae := (mem_ae_iff_prob_eq_one hcc).mpr hccone
  have hgridae := ae_all_iff.mpr fun m => ae_all_iff.mpr fun R => (hgrid m R).2
  filter_upwards [hccae, hlarge.2, hgridae] with j hj hlarge hgrid
  exact ⟨⟨hj, hlarge⟩, hgrid⟩

end SpontaneousStochasticity.Tight
