module

public import SpontaneousStochasticity.Defect.CutoffTiles
import SpontaneousStochasticity.Defect.CoarseTileTails
import SpontaneousStochasticity.Defect.EllipticityDepths
import SpontaneousStochasticity.Defect.TailPrefactor
import SpontaneousStochasticity.Defect.TailConcentration

/-! # The common coarse-ellipticity event -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory
open CoarseObservables (relativeCoarseEllipticity)

/-- The exact number of depth-j tiles, as a real power. -/
theorem finiteCutoff_descendants_card_rpow {d : ℕ} (Q : TriadicCube d) (j : ℕ) :
    ((descendantsAtDepth Q j).card : ℝ) = (3 : ℝ) ^ ((d : ℝ) * (j : ℝ)) := by
  rw [descendantsAtDepth_card, ← pow_mul, Nat.cast_pow, ← Real.rpow_natCast,
    Nat.cast_mul, Nat.cast_ofNat]

private theorem finiteCutoff_union_le_card {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (T : Finset I) (E : I → Set Ω)
    {B : ℝ} (h : ∀ i ∈ T, μ.real (E i) ≤ B) :
    μ.real (⋃ i ∈ T, E i) ≤ (T.card : ℝ) * B := by
  refine (measureReal_biUnion_finset_le T E).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- At every cube above the cutoff, the relative ellipticity at exponent
(1/48) exceeds a deterministic threshold with stretched-exponentially
small probability in the scale gap. -/
theorem finiteCutoff_ellipticity_tail {d : ℕ} [NeZero d] {A₀ ι : ℝ}
    (hA : 1 ≤ A₀) (hι : 1 ≤ ι) :
    ∃ M C c : ℝ, 0 < M ∧ 0 < C ∧ 0 < c ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
      {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
      (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (ν : {v : ℝ // 0 < v}) (s₀ : {v : ℝ // 0 < v})
      (_hm : ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
          (finiteRangeCoeffFamily hκ ν ω) (1 / 64) s₀) (ENNReal.ofReal p) P.toMeasure ≤
            ENNReal.ofReal (A₀ * p ^ ι))
      (Q : TriadicCube d) (n : ℕ), Q.scale - (n : ℤ) = r →
      P.toMeasure.real {ω | M < relativeCoarseEllipticity Q
        (finiteRangeCoeffFamily hκ ν ω) (1 / 48) s₀} ≤
        C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ))) := by
  let m := 2 * A₀ + 1
  let M := 2 * (m ^ (1 / 2 : ℝ) + (1 - (3 : ℝ) ^ (-(1 / 192 : ℝ)))⁻¹) ^ 2
  have hm₀ : 0 < m := by dsimp [m]; linarith
  have hbase : (3 : ℝ) ^ (-(1 / 192 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hM : 0 < M := by
    have hh := sub_pos.mpr hbase
    dsimp only [M]
    positivity
  obtain ⟨c₁, hc₁, hcoarse⟩ := finiteCutoff_coarse_tile_tail (d := d) hA hι
  have hA₀ := zero_lt_one.trans_le hA
  have hι₀ := zero_lt_one.trans_le hι
  let K := Real.exp 1 * A₀
  have hK : 0 < K := by dsimp only [K]; positivity
  let c₂ := K⁻¹ ^ (1 / ι)
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos (inv_pos.mpr hK) _
  let b := 1 / (96 * ι)
  have hb : 0 < b := by dsimp only [b]; positivity
  let c₀ := min c₁ c₂
  have hc₀ : 0 < c₀ := lt_min hc₁ hc₂
  obtain ⟨C₀, hC₀, hAbsorb⟩ := finiteCutoff_absorb_geometric_prefactor
    (a := (d : ℝ) + 1) (by positivity) hb hc₀
  let c := min (c₀ / 2) b
  refine ⟨M, 3 * Real.exp 1 * C₀, c, hM, by positivity, lt_min (by positivity) hb, ?_⟩
  intro γ cstar P hP κ r hκ ν s₀ hm Q n hr
  classical
  let F := finiteRangeCoeffFamily hκ ν
  let D := fun R ω => relativeCoarseEllipticity R (F ω) (1 / 64) s₀
  let U := fun R ω => (s₀ : ℝ)⁻¹ * coarseBMatrixNorm R (F ω)
  let L := fun R ω => (s₀ : ℝ) * coarseSigmaStarInvMatrixNorm R (F ω)
  let E := fun R => {ω | (3 : ℝ) ^ ((n : ℝ) / 96) < D R ω}
  let H := fun R => {ω | m < U R ω ∨ m < L R ω}
  let Γ := fun j => ⋃ R ∈ descendantsAtDepth Q j, H R
  let I := (Finset.range (n + 1)).filter (fun j => 2 * j < n)
  let X := Real.exp 1 * Real.exp (-c₀ * (3 : ℝ) ^ (b * (n : ℝ)))
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hrate {c' a' : ℝ} (hc' : c₀ ≤ c') (ha' : b * (n : ℝ) ≤ a') :
      Real.exp (-c' * (3 : ℝ) ^ a') ≤ Real.exp (-c₀ * (3 : ℝ) ^ (b * (n : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul hc' (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha')
      (Real.rpow_nonneg (by norm_num) _) (hc₀.le.trans hc')
  have hdeep (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q n) : P.toMeasure.real (E R) ≤ X := by
    have hRr := (scale_eq_sub_of_mem_descendantsAtDepth hR).trans hr
    have ht := (finiteCutoff_cutoff_tile_bounds hP hκ ν s₀ r hA₀ hι₀ hm R hRr).1
    have h := finiteCutoff_tail_of_gammaSigma hK (one_div_pos.mpr hι₀)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((n : ℝ) / 96)) ht
    have hexp : ((3 : ℝ) ^ ((n : ℝ) / 96) / K) ^ (1 / ι) =
        c₂ * (3 : ℝ) ^ (b * (n : ℝ)) := by
      rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hK.le) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      congr 1
      dsimp only [b]
      ring
    rw [hexp, ← neg_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hrate (min_le_right _ _) le_rfl) (Real.exp_pos _).le)
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hcoarse' (j : ℕ) (hj : j ∈ I) (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
      P.toMeasure.real (H R) ≤ 2 * X := by
    have hjn : 2 * j < n := (Finset.mem_filter.mp hj).2
    have hRr : R.scale - ((n - j : ℕ) : ℤ) = r := by
      have hh := scale_eq_sub_of_mem_descendantsAtDepth hR
      rw [Nat.cast_sub (by omega)]
      omega
    have h := hcoarse hP hκ ν s₀ hm R (n - j) hRr
    have he : b * (n : ℝ) ≤ (d : ℝ) * ((n - j : ℕ) : ℝ) / (2 * ι) := by
      rw [Nat.cast_sub (by omega)]
      have hj' : 2 * (j : ℝ) < (n : ℝ) := by exact_mod_cast hjn
      have hnj : 0 ≤ (n : ℝ) - (j : ℝ) := by linarith only [hj', Nat.cast_nonneg (α := ℝ) j]
      have hmul := le_mul_of_one_le_left hnj hd
      have hi2 : 0 < 2 * ι := by positivity
      apply (le_div_iff₀ hi2).2
      have heq : b * (n : ℝ) * (2 * ι) = (n : ℝ) / 48 := by
        dsimp only [b]
        field_simp; ring
      rw [heq]
      linarith only [hj', hmul, Nat.cast_nonneg (α := ℝ) j]
    exact h.trans ((mul_le_mul_of_nonneg_left (hrate (min_le_left _ _) he) (by positivity)).trans_eq (by
      dsimp only [X]
      ring))
  have hsub : {ω | M < relativeCoarseEllipticity Q (F ω) (1 / 48) s₀} ⊆
      (⋃ R ∈ descendantsAtDepth Q n, E R) ∪ ⋃ j ∈ I, Γ j := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
    have htile (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q n) :
        D R ω ≤ (3 : ℝ) ^ ((n : ℝ) / 96) := le_of_not_gt (hn.1 R hR)
    have hmax {j : ℕ} (hj : 2 * j < n) :
        (s₀ : ℝ)⁻¹ * maxDescendantBMatrixNormAtScale Q (Q.scale - (j : ℤ)) (F ω) ≤ m ∧
        (s₀ : ℝ) * maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (j : ℤ)) (F ω) ≤ m := by
      let S := descendantsAtScale Q (Q.scale - (j : ℤ))
      have hle : Q.scale - (j : ℤ) ≤ Q.scale := by omega
      have hS : S.Nonempty := descendantsAtScale_nonempty Q hle
      have hSd : S = descendantsAtDepth Q j := by
        rw [show S = descendantsAtScale Q (Q.scale - (j : ℤ)) by rfl,
          descendantsAtScale_eq_descendantsAtDepth Q hle, show
          (Q.scale - (Q.scale - (j : ℤ))).toNat = j by omega]
      have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩
      have hbnd (R : TriadicCube d) (hR : R ∈ S) : U R ω ≤ m ∧ L R ω ≤ m := by
        rw [hSd] at hR
        have hbad : ω ∉ H R := fun hh => hn.2 j hjI (Set.mem_iUnion.2 ⟨R, Set.mem_iUnion.2 ⟨hR, hh⟩⟩)
        exact ⟨le_of_not_gt (fun h => hbad (Or.inl h)), le_of_not_gt (fun h => hbad (Or.inr h))⟩
      have hbound {a : ℝ} (ha : 0 ≤ a) (f : TriadicCube d → ℝ)
          (h : ∀ R ∈ S, a * f R ≤ m) : a * finsetSupReal S f ≤ m := by
        obtain ⟨R, hR, he⟩ := Finset.exists_mem_eq_sup' hS f
        have hmR := finsetSupReal_le S hS (fun W hW => he ▸ Finset.le_sup' f hW)
        exact (mul_le_mul_of_nonneg_left hmR ha).trans (h R hR)
      exact ⟨hbound (inv_nonneg.mpr s₀.2.le) _ (fun R hR => (hbnd R hR).1),
        hbound s₀.2.le _ (fun R hR => (hbnd R hR).2)⟩
    exact (not_lt_of_ge (finiteCutoff_ellipticity_of_depth_split Q (F ω) s₀ n hm₀.le htile (fun _ hj => hmax hj))) hω
  have hcount {j : ℕ} (hj : j ≤ n) : ((descendantsAtDepth Q j).card : ℝ) ≤
      (3 : ℝ) ^ ((d : ℝ) * (n : ℝ)) := by
    rw [finiteCutoff_descendants_card_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (Nat.cast_nonneg _))
  have h₁ := finiteCutoff_union_le_card (descendantsAtDepth Q n) E hdeep
  have h₂ : P.toMeasure.real (⋃ j ∈ I, Γ j) ≤
      (I.card : ℝ) * ((3 : ℝ) ^ ((d : ℝ) * (n : ℝ)) * (2 * X)) := by
    apply finiteCutoff_union_le_card
    intro j hj
    exact (finiteCutoff_union_le_card (descendantsAtDepth Q j) H (hcoarse' j hj)).trans
      (mul_le_mul_of_nonneg_right (hcount (by have := (Finset.mem_filter.mp hj).2; omega)) (by positivity))
  have hI : (I.card : ℝ) ≤ (3 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simpa only [Finset.card_range] using
      (finiteCutoff_succ_le_three_pow n) : ((Finset.range (n + 1)).card ≤ 3 ^ n))
  have h1pow : (1 : ℝ) ≤ (3 : ℝ) ^ (n : ℝ) := Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _)
  have hsum : P.toMeasure.real {ω | M < relativeCoarseEllipticity Q (F ω) (1 / 48) s₀} ≤
      3 * Real.exp 1 * ((3 : ℝ) ^ (((d : ℝ) + 1) * (n : ℝ)) *
        Real.exp (-c₀ * (3 : ℝ) ^ (b * (n : ℝ)))) := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add (h₁.trans (mul_le_mul_of_nonneg_right (hcount le_rfl) hX))
      (h₂.trans (mul_le_mul_of_nonneg_right hI (by positivity)))).trans ?_
    have hup := mul_le_mul_of_nonneg_right h1pow
      (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((d : ℝ) * (n : ℝ))) hX)
    rw [add_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 3), one_mul]
    dsimp only [X] at hup ⊢
    linarith only [hup]
  refine hsum.trans ((mul_le_mul_of_nonneg_left (hAbsorb n) (by positivity)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))) (by positivity) (by positivity)

end SpontaneousStochasticity.Defect
