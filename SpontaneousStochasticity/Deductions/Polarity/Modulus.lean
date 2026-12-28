module

public import SpontaneousStochasticity.PathResults.Interfaces.Events
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.PathModulus.InvertScale
import SpontaneousStochasticity.Viscous.Data.Freezing
import SpontaneousStochasticity.PathResults.ExitGrid.Events
import SpontaneousStochasticity.Event.Hull
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # The almost sure logarithmic modulus from the viscous exit grid -/

public section

namespace SpontaneousStochasticity.Deductions.Polarity

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Tight PathResults PathModulus
open scoped ENNReal NNReal Topology

/-- The least scale gap grows at most linearly after exponentiation. -/
theorem gap_bound (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ), m ≠ 0 → ∀ q : ℕ,
      isLimitGridGap d c m q → (3 : ℝ) ^ q ≤ C * m.natAbs := by
  let C : ℝ := (3 : ℝ) ^ (d + 3) + 3 * (8 * d / c)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m hm q hq
  have hm₁ : 1 ≤ (m.natAbs : ℝ) := by
    exact_mod_cast (show 1 ≤ m.natAbs by omega)
  by_cases he : q = d + 3
  · rw [he]
    calc
      _ ≤ C := le_add_of_nonneg_right (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by dsimp [C]; positivity) hm₁
  · have hprev : (3 : ℝ) ^ (q - 1) < (8 * d * m.natAbs : ℝ) / c := by
      by_contra! h
      have hmin := hq.2 (show q - 1 ∈ _ from ⟨by have := hq.1.1; omega, h⟩)
      have := hq.1.1
      omega
    calc
      (3 : ℝ) ^ q = (3 : ℝ) ^ (q - 1) * 3 := by
        rw [← pow_succ, show q - 1 + 1 = q by have := hq.1.1; omega]
      _ ≤ ((8 * d * m.natAbs : ℝ) / c) * 3 :=
        mul_le_mul_of_nonneg_right hprev.le (by norm_num)
      _ = (3 * (8 * d / c)) * m.natAbs := by ring
      _ ≤ C * m.natAbs := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity)

private theorem gridTime_eq_window (γ c : ℝ) (N q : ℕ) :
    gridTime γ c N q = modulusGridTime γ c (-(N : ℤ)) q := by
  unfold gridTime modulusGridTime limitGridInnerScale
  ring

private theorem increment_le_modulus {d : ℕ} (w : ContinuousPath (Vec d))
    {s t T h : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (hh : t - s ≤ h) :
    euclideanDist (w t) (w s) ≤ SpontaneousStochasticity.Classical.pathModulus w T h := by
  have hc : Continuous (fun t ↦ HilbertVec.ofVec (w t)) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp w.continuous
  obtain ⟨R, hR⟩ :=
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image hc).isBounded.exists_norm_le
  refine le_csSup (s := {r | ∃ a b : ℝ≥0, a ≤ b ∧ b ≤ T ∧ b - a ≤ h ∧
    r = euclideanDist (w b) (w a)}) ?_ ⟨s, t, hst, ht, hh, rfl⟩
  refine ⟨R + R, ?_⟩
  rintro r ⟨a, b, hab, hb, _, rfl⟩
  rw [euclideanDist_eq_norm_sub_ofVec, ← dist_eq_norm]
  exact (dist_le_norm_add_norm _ _).trans (add_le_add
    (hR _ ⟨b, ⟨zero_le, hb⟩, rfl⟩) (hR _ ⟨a, ⟨zero_le, hab.trans hb⟩, rfl⟩))

private theorem strictModulus_isOpen {d : ℕ} (T h : ℝ≥0) (r : ℝ) :
    IsOpen {w : ContinuousPath (Vec d) | r < SpontaneousStochasticity.Classical.pathModulus w T h} := by
  have heq : {w : ContinuousPath (Vec d) | r < SpontaneousStochasticity.Classical.pathModulus w T h} =
      ⋃ (s : ℝ≥0) (t : ℝ≥0) (_ : s ≤ t) (_ : t ≤ T) (_ : t - s ≤ h),
        {w : ContinuousPath (Vec d) | r < euclideanDist (w t) (w s)} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hw => ?_, ?_⟩
    · obtain ⟨b, ⟨s, t, hst, ht, hh, rfl⟩, hb⟩ :=
        exists_lt_of_lt_csSup (show {b | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ t - s ≤ h ∧
          b = euclideanDist (w t) (w s)}.Nonempty from ⟨_, 0, 0, le_rfl, zero_le, by simp, rfl⟩)
          hw
      exact ⟨s, t, hst, ht, hh, hb⟩
    · rintro ⟨s, t, hst, ht, hh, hb⟩
      exact hb.trans_le (increment_le_modulus w hst ht hh)
  rw [heq]
  have hc (t : ℝ≥0) : Continuous (fun (w : ContinuousPath (Vec d)) ↦ HilbertVec.ofVec (w t)) :=
    (HilbertVec.continuousLinearEquivVec d).symm.continuous.comp (ContinuousPath.continuous_eval t)
  simp only [euclideanDist_eq_norm_sub_ofVec]
  exact isOpen_iUnion fun s => isOpen_iUnion fun t => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt continuous_const ((hc t).sub (hc s)).norm

private theorem inverse_gridTime_le {γ c C : ℝ} (hg : γ ≤ 1 / 32) (hc : 0 < c)
    (hC : 0 < C) {N q : ℕ} (hq : (3 : ℝ) ^ q ≤ C * N) :
    (gridTime γ c N q)⁻¹ ≤
      ((4 / c) * (3 : ℝ) ^ (2 - γ) * C ^ (1 - γ)) *
        (N : ℝ) ^ (1 - γ) * (3 : ℝ) ^ ((2 - γ) * (N : ℝ)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hscale : (3 : ℝ) ^ (-((2 - γ) * (-(N : ℝ) - 1))) =
      (3 : ℝ) ^ (2 - γ) * (3 : ℝ) ^ ((2 - γ) * (N : ℝ)) := by
    rw [← Real.rpow_add h3]
    congr 1
    ring
  have hgap : (3 : ℝ) ^ (-(-(1 - γ) * (q : ℝ))) = ((3 : ℝ) ^ q) ^ (1 - γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]
    congr 1
    ring
  have hq' := Real.rpow_le_rpow (pow_nonneg h3.le _) hq (by linarith only [hg] : 0 ≤ 1 - γ)
  rw [Real.mul_rpow hC.le (Nat.cast_nonneg N)] at hq'
  rw [gridTime_eq_window, modulusGridTime_eq, Int.cast_neg, Int.cast_natCast,
    mul_inv, mul_inv, inv_div, ← Real.rpow_neg h3.le, ← Real.rpow_neg h3.le, hscale, hgap]
  calc
    _ ≤ 4 / c * ((3 : ℝ) ^ (2 - γ) * (3 : ℝ) ^ ((2 - γ) * (N : ℝ))) *
        (C ^ (1 - γ) * (N : ℝ) ^ (1 - γ)) := by gcongr
    _ = _ := by ring

private theorem tails_summable {d : ℕ} (hd : 2 ≤ d) {γ c C : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < c) (hC : 0 < C) (k : ℕ → ℕ)
    (hk : ∀ N : ℕ, 1 ≤ N → (3 : ℝ) ^ k N ≤ C * N) (T : ℝ≥0) :
    (∑' n : ℕ, ENNReal.ofReal ((2 + (T : ℝ) / gridTime γ c (n + 1) (k (n + 1))) *
        Real.exp (-4 * d * ((n + 1 : ℕ) : ℝ)))) ≠ ⊤ := by
  let r : ℝ := 9 * Real.exp (-(4 * d : ℝ))
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have he : (9 : ℝ) < Real.exp (4 * d) :=
      (show (9 : ℝ) ≤ 4 * d + 1 by linarith only [hd']).trans_lt
        (Real.add_one_lt_exp (by positivity))
    dsimp [r]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr he
  let B := (4 / c) * (3 : ℝ) ^ (2 - γ) * C ^ (1 - γ)
  let D := 2 + (T : ℝ) * B
  have hs : Summable (fun n : ℕ => D * (n + 1 : ℝ) * r ^ (n + 1)) := by
    have hs' := (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hr₀]; exact hr₁)).mul_left D
    simpa only [Nat.cast_add, Nat.cast_one, pow_one, mul_assoc] using (summable_nat_add_iff 1).mpr hs'
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
  let N := n + 1
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hn₁ : (N : ℝ) ^ (1 - γ) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hN (show 1 - γ ≤ 1 by linarith only [hg.1])).trans_eq
      (Real.rpow_one _)
  have hn₂ : (3 : ℝ) ^ ((2 - γ) * (N : ℝ)) ≤ (9 : ℝ) ^ N := calc
    _ ≤ (3 : ℝ) ^ ((2 : ℝ) * (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith only [hg.1]) (Nat.cast_nonneg N))
    _ = _ := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) 2 (N : ℝ), Real.rpow_natCast,
        Real.rpow_two]
      norm_num
  have hi : (gridTime γ c N (k N))⁻¹ ≤
      B * (N : ℝ) ^ (1 - γ) * (3 : ℝ) ^ ((2 - γ) * (N : ℝ)) :=
    inverse_gridTime_le hg.2 hc hC (hk N (by omega))
  have hinv : (gridTime γ c N (k N))⁻¹ ≤ B * (N : ℝ) * (9 : ℝ) ^ N :=
    hi.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn₁ (by dsimp [B]; positivity)) hn₂
      (by positivity) (by dsimp [B]; positivity))
  have hnum : 2 + (T : ℝ) / gridTime γ c N (k N) ≤ D * (N : ℝ) * (9 : ℝ) ^ N := by
    rw [div_eq_mul_inv]
    have hprod : 1 ≤ (N : ℝ) * (9 : ℝ) ^ N :=
      one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ (by norm_num))
    have hprod' := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_one] at hprod'
    calc
      _ ≤ 2 * ((N : ℝ) * (9 : ℝ) ^ N) + (T : ℝ) * (B * (N : ℝ) * (9 : ℝ) ^ N) :=
        add_le_add hprod' (mul_le_mul_of_nonneg_left hinv T.2)
      _ = _ := by dsimp [D]; ring
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (D * (N : ℝ) * (9 : ℝ) ^ N) * Real.exp (-4 * d * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hnum (Real.exp_nonneg _)
    _ = _ := by
      rw [show -4 * d * (N : ℝ) = (N : ℝ) * -(4 * d : ℝ) by ring, Real.exp_nat_mul]
      dsimp [r, N]
      rw [mul_pow, mul_assoc, Nat.cast_add, Nat.cast_one]

/-- Proposition 2.9(iii) at a regular sample carrying the viscous grid bounds. -/
theorem logarithmic_of_grid {d : ℕ} (hd : 2 ≤ d) {γ c : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ → ℕ),
      (∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) →
      ∀ (j : OmegaReg d γ), gridBounds hd hg c k j →
      ∀ (neg : Bool) (L : Family d),
        isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L →
      ∀ (T : ℝ≥0) (x : Vec d), ∀ᵐ w ∂(L x).toMeasure,
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
          ∀ s t : ℝ≥0, s < t → t ≤ T → (t : ℝ) - (s : ℝ) ≤ δ →
            vecNorm (w t - w s) ≤
              C * δ ^ (1 / (2 - γ)) * (Real.log (2 / δ)) ^ ((1 - γ) / (2 - γ)) := by
  obtain ⟨C, hC, hgap⟩ := gap_bound d hc
  let D := (27 * (4 / c) * (3 : ℝ) ^ (2 - γ) * (C / Real.log 3) ^ (1 - γ)) ^ (1 / (2 - γ))
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨Real.sqrt d * D, by dsimp [D]; positivity, ?_⟩
  intro k hk j hj neg L hL T x
  by_cases hT : 0 < T
  swap
  · exact Eventually.of_forall fun w => ⟨1, zero_lt_one, fun δ hδ s t hst ht _ =>
      ((show 0 ≤ s from zero_le).not_gt (hst.trans_le (ht.trans (le_of_not_gt hT)))).elim⟩
  let q (m : {m : ℤ // m ≠ 0}) := k m.1.natAbs
  have hq (m : {m : ℤ // m ≠ 0}) : isLimitGridGap d c m.1 (q m) :=
    ExitGrid.gap_at_abs hk m.2
  let E (N : ℕ) := {w : ContinuousPath (Vec d) | Real.sqrt d * (3 : ℝ) ^ (-(N : ℤ)) <
    SpontaneousStochasticity.Classical.pathModulus w T (gridTime γ c N (k N)).toNNReal}
  have htail : ∀ᶠ N in atTop, (L x).toMeasure (E N) ≤
      ENNReal.ofReal ((2 + (T : ℝ) / gridTime γ c N (k N)) * Real.exp (-4 * d * (N : ℝ))) := by
    filter_upwards [(hj neg).1 {x} isCompact_singleton T hT] with N hN
    obtain ⟨b, hb, hbnd⟩ := hN
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hL x)
      (strictModulus_isOpen T _ _)).trans ?_
    have hevent : ∀ᶠ ν : Ioi (0 : ℝ) in comap Subtype.val (𝓝[>] (0 : ℝ)),
        (livePathLawFor hd hg (if neg then Gauge.negateOmegaReg j else j) ν x).toMeasure (E N) ≤
          ENNReal.ofReal ((2 + (T : ℝ) / gridTime γ c N (k N)) * Real.exp (-4 * d * (N : ℝ))) := by
      have hν : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ)
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      exact (hν.eventually_lt_const hb).mono fun ν hν => hbnd ν hν.le x (mem_singleton x)
    let := Closed.closedCube_positiveViscosity_neBot
    exact liminf_le_of_le (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
      (fun a ha => (hevent.and ha).exists.elim fun _ h => h.2.trans h.1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
  let bad (n : ℕ) := if N₀ ≤ n + 1 then E (n + 1) else ∅
  have hsum : (∑' n, (L x).toMeasure (bad n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (tails_summable hd hg hc hC k
      (fun N hN => by simpa using hgap N (by omega) (k N) (hk N hN)) T)
      (ENNReal.tsum_le_tsum fun n => ?_)
    by_cases hn : N₀ ≤ n + 1
    · simpa only [bad, ite_eq_left hn] using hN₀ (n + 1) hn
    · simp [bad, hn]
  filter_upwards [ae_eventually_notMem hsum] with w hw
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hw.and (eventually_ge_atTop N₀))
  have hgood (n : ℕ) (hn : M ≤ n) : w ∉ E (n + 1) := by
    obtain ⟨hnw, hn₀⟩ := hM n hn
    simpa [bad, show N₀ ≤ n + 1 by omega] using hnw
  let m₀ := modulusNegativeScale M
  refine ⟨modulusGridTime γ c m₀.1 (q m₀), modulusGridTime_pos hc _ _, ?_⟩
  intro δ hδ s t hst ht hdist
  obtain ⟨n, hn, hδ₁, hδ₂⟩ := modulusGridTime_bracket hg hc₁ q M hδ.1 hδ.2
  let m := modulusNegativeScale n
  let h := modulusGridTime γ c m.1 (q m)
  have hh : 0 < h := modulusGridTime_pos hc _ _
  have heq : gridTime γ c (n + 1) (k (n + 1)) = h := by
    rw [gridTime_eq_window]
    dsimp only [h, q, m]
    rw [modulusNegativeScale_natAbs]
    rw [Nat.cast_add, Nat.cast_one]
    rfl
  have hdist' : t - s ≤ h.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_sub hst.le, Real.coe_toNNReal _ hh.le]
    exact hdist.trans hδ₂
  have hG : SpontaneousStochasticity.Classical.pathModulus w T h.toNNReal ≤
      Real.sqrt d * (3 : ℝ) ^ m.1 := by
    have hng := hgood n hn
    change ¬ Real.sqrt d * (3 : ℝ) ^ (-(↑(n + 1 : ℕ) : ℤ)) <
      SpontaneousStochasticity.Classical.pathModulus w T
        (gridTime γ c (n + 1) (k (n + 1))).toNNReal at hng
    rw [heq, Nat.cast_add, Nat.cast_one] at hng
    exact le_of_not_gt hng
  have hB := modulus_scale_le_logarithmic hg hc hc₁ hC q hq
    (fun m => hgap m.1 m.2 _ (hq m)) n hδ.1 hδ₁ hδ₂
  rw [viscous_vecNorm_eq_euclideanNorm, ← euclideanDist]
  exact ((increment_le_modulus w hst.le ht hdist').trans hG).trans
    ((mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _)).trans_eq (by dsimp [D]; ring))

/-- The pointwise grid conclusions of Lemma 7.13 for supplied exit events. -/
@[expose] def gridBoundsStmt : Prop :=
  ∀ {d : ℕ} {γ c : ℝ} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1 / 32}
    {P : ProbabilityMeasure (ShellSequence d)} {A : ExitEvents d} {k : ℕ → ℕ},
    0 < c → (∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N)) →
    ∀ {C : ℝ}, (∀ᶠ N in atTop, (3 : ℝ) ^ (k N) ≤ C * N) →
    (∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z)) →
    ∀ {B : Set (ShellSequence d)} (j : OmegaReg d γ),
      j.1 ∈ gridEvent B A k → gridBounds hd hg c k j

end SpontaneousStochasticity.Deductions.Polarity
