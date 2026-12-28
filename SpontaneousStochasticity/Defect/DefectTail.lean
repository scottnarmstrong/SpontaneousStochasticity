module

public import SpontaneousStochasticity.Defect.EllipticityTail
public import SpontaneousStochasticity.Defect.TruncatedConcentration
import SpontaneousStochasticity.Defect.DefectMeasurable
import SpontaneousStochasticity.Defect.TailAssembly
import SpontaneousStochasticity.Defect.TailPrefactor
import Homogenization.Besov.Poincare.Projection

/-! # The Step 3 tail from the decay of the directional mean response -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization (Mat Vec TriadicCube scalarMatrix originCube descendantsAtDepth descendantsAtScale
  descendantsAverage descendantsAtScale_nonempty descendantsAtScale_eq_descendantsAtDepth
  scale_eq_sub_of_mem_descendantsAtDepth mem_descendantsAtDepth_add)
open Homogenization.Book.Ch02 MeasureTheory Grad
open CoarseObservables (relativeCoarseEllipticity)

private theorem finiteCutoff_union_le_count {Ω I : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (T : Finset I) (E : I → Set Ω)
    {B : ℝ} (h : ∀ i ∈ T, μ.real (E i) ≤ B) :
    μ.real (⋃ i ∈ T, E i) ≤ (T.card : ℝ) * B := by
  refine (measureReal_biUnion_finset_le T E).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- At gaps of at least four, concentration of the truncated defect and
fine-scale summation convert directional mean decay into the stronger
rate (min(1/192, α/8)) off a common exceptional event. -/
theorem finiteCutoff_defect_tail_of_mean_decay {d : ℕ} [NeZero d] {A₀ ι B α : ℝ}
    (hA : 1 ≤ A₀) (hι : 1 ≤ ι) (hB : 0 ≤ B) (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C D c : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
      (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (ν : {v : ℝ // 0 < v}),
      let μ := shellSkewCoeffLaw P ν hκ
      let s₀ : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ,
        (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1⟩
      (_hm : ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
          (finiteRangeCoeffFamily hκ ν ω) (1 / 64) s₀) (ENNReal.ofReal p) P.toMeasure ≤
            ENNReal.ofReal (A₀ * p ^ ι)) →
      (_hJ : ∀ k : ℤ, r ≤ k → shellMeanDefect μ k ≤ B * (3 : ℝ) ^ (-α * ((k - r : ℤ) : ℝ))) →
      ∀ (Q : TriadicCube d) (n : ℕ), Q.scale - (n : ℤ) = r → 4 ≤ n →
      let η := fun ω => HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
        (finiteRangeCoeffFamily hκ ν ω) (scalarMatrix s₀)
      P.toMeasure.real {ω | D * (3 : ℝ) ^ (-min (1 / 192) (α / 8) * (n : ℝ)) < η ω} ≤
        C * Real.exp (-c * (3 : ℝ) ^ (c * (n : ℝ))) := by
  obtain ⟨M, C₁, c₁, hM, hC₁, hc₁, htail⟩ := finiteCutoff_ellipticity_tail (d := d) hA hι
  obtain ⟨c₂, hc₂, htrunc⟩ := finiteCutoff_truncated_defect_tail (d := d) hM
  let R := (1 - (3 : ℝ) ^ (-(1 / 16 : ℝ))) / (1 - (3 : ℝ) ^ (-(1 / 48 : ℝ)))
  have hR : 0 ≤ R := by
    have h1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3)
      (by norm_num : -(1 / 16 : ℝ) < 0)
    have h2 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3)
      (by norm_num : -(1 / 48 : ℝ) < 0)
    exact div_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2.le)
  let A := 2 * (d : ℝ) * B + 1
  let D := Real.sqrt (A + R * M)
  have hA₁ : 0 < A := by dsimp only [A]; positivity
  have hD : 0 < D := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hA₁ (mul_nonneg hR hM.le))
  let a := min c₁ (c₂ * (3 : ℝ) ^ (-(d : ℝ) - 2 * α))
  let b := min (c₁ / 4) (1 / 8)
  have ha : 0 < a := lt_min hc₁ (mul_pos hc₂ (by positivity))
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  obtain ⟨C₀, hC₀, hAbsorb⟩ := finiteCutoff_absorb_geometric_prefactor
    (a := (d : ℝ) + 1) (by positivity) hb ha
  let C := (2 * C₁ + Real.exp 1) * C₀
  let c := min (a / 2) b
  refine ⟨C, D, c, by dsimp only [C]; positivity, hD, lt_min (by positivity) hb, ?_⟩
  intro γ cstar P hP κ r hκ ν μ s₀ hm hJ Q n hr hn η
  classical
  let F := finiteRangeCoeffFamily hκ ν
  let Z := fun T ω => relativeCoarseEllipticity T (F ω) (1 / 48) s₀
  let Δ := fun T ω => normalizedBlockResponseMax T (F ω) (scalarMatrix s₀)
  let t := (n + 3) / 4
  let N := (n + 1) / 2
  let k := n - t
  let S := descendantsAtDepth Q k
  let I := Finset.range N
  let h := (3 : ℝ) ^ (-α * ((t : ℕ) : ℝ))
  let E₁ : Set (ShellSequence d) := {ω | M < Z Q ω}
  let E₂ := fun T => {ω | M < Z T ω}
  let E₃ := fun j T => {ω |
    2 * (d : ℝ) * shellMeanDefect μ (r + (t : ℤ)) + h <
      descendantsAverage T (k - j) (fun W => min (Δ W ω) (2 * M))}
  let E := E₁ ∪ (⋃ T ∈ S, E₂ T) ∪ ⋃ j ∈ I, ⋃ T ∈ descendantsAtDepth Q j, E₃ j T
  have ht₁ : t ≤ n := by dsimp only [t]; omega
  have ht₄ : (n : ℝ) / 4 ≤ (t : ℝ) := by
    have ht' : n ≤ 4 * t := by dsimp only [t]; omega
    linarith only [show (n : ℝ) ≤ 4 * (t : ℝ) by exact_mod_cast ht']
  have ht₅ : (t : ℝ) ≤ (n : ℝ) / 4 + 1 := by
    have ht' : 4 * t ≤ n + 4 := by dsimp only [t]; omega
    linarith only [show 4 * (t : ℝ) ≤ (n : ℝ) + 4 by exact_mod_cast ht']
  have hN₂ : (n : ℝ) / 2 ≤ (N : ℝ) := by
    have hN' : n ≤ 2 * N := by dsimp only [N]; omega
    linarith only [show (n : ℝ) ≤ 2 * (N : ℝ) by exact_mod_cast hN']
  have hjk {j : ℕ} (hj : j ∈ I) : j ≤ k := by
    have hj' := Finset.mem_range.mp hj
    dsimp only [N, t, k] at *
    omega
  have hscale {j : ℕ} (hj : j ≤ k) {T : TriadicCube d}
      (hT : T ∈ descendantsAtDepth Q j) :
      T.scale - ((k - j : ℕ) : ℤ) = r + (t : ℤ) := by
    have hle : j ≤ n := hj.trans (Nat.sub_le _ _)
    have hs := scale_eq_sub_of_mem_descendantsAtDepth hT
    dsimp only [k] at hj ⊢
    rw [Nat.cast_sub hj, Nat.cast_sub ht₁]
    omega
  have hpoint (ω : ShellSequence d) (hw : ω ∉ E) :
      η ω ≤ D * (3 : ℝ) ^ (-min (1 / 192) (α / 8) * (n : ℝ)) := by
    simp only [E, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hw
    have hZQ : Z Q ω ≤ M := le_of_not_gt hw.1.1
    have hZ (T : TriadicCube d) (hT : T ∈ S) : Z T ω ≤ M :=
      le_of_not_gt (hw.1.2 T hT)
    have hcoarse (j : ℕ) (hj : j < N) :
        maxDescendantNormalizedBlockResponseAtScale Q (Q.scale - (j : ℤ)) (F ω)
          (scalarMatrix s₀) ≤ A * (3 : ℝ) ^ (-α * (n : ℝ) / 4) := by
      have hle : Q.scale - (j : ℤ) ≤ Q.scale := by omega
      refine finsetSupReal_le _ (descendantsAtScale_nonempty Q hle) ?_
      intro T hT
      rw [descendantsAtScale_eq_descendantsAtDepth Q hle, show
        (Q.scale - (Q.scale - (j : ℤ))).toNat = j by omega] at hT
      have hjI : j ∈ I := Finset.mem_range.mpr hj
      have hjk' := hjk hjI
      have hgood (W : TriadicCube d) (hW : W ∈ descendantsAtDepth T (k - j)) : Z W ω ≤ M := by
        apply hZ
        have hTW := mem_descendantsAtDepth_add hT hW
        rw [Nat.add_sub_of_le hjk'] at hTW
        exact hTW
      have hΔ := finiteCutoff_defect_le_average_truncated T (k - j) (F ω) s₀ hM.le hgood
      have hbad : ω ∉ E₃ j T := hw.2 j hjI T hT
      have hbound := le_of_not_gt (show ¬ 2 * (d : ℝ) * shellMeanDefect μ (r + (t : ℤ)) + h <
        descendantsAverage T (k - j) (fun W => min (Δ W ω) (2 * M)) from hbad)
      have hmean := hJ (r + (t : ℤ)) (by omega)
      rw [show (r + (t : ℤ) - r : ℤ) = (t : ℤ) by omega, Int.cast_natCast] at hmean
      refine hΔ.trans (hbound.trans ?_)
      have htval : h ≤ (3 : ℝ) ^ (-α * (n : ℝ) / 4) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [ht₄, hα]
      have hM' := mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 2 * (d : ℝ))
      have hpow : 2 * (d : ℝ) * (B * h) + h = A * h := by dsimp only [A]; ring
      exact ((add_le_add hM' (le_refl h)).trans_eq hpow).trans (mul_le_mul_of_nonneg_left htval hA₁.le)
    let e := min (1 / 192 : ℝ) (α / 8)
    have he : 2 * e ≤ α / 4 := by linarith only [min_le_right (1 / 192 : ℝ) (α / 8)]
    have he' : 2 * e ≤ 1 / 96 := by linarith only [min_le_left (1 / 192 : ℝ) (α / 8)]
    have hpow₁ : (3 : ℝ) ^ (-α * (n : ℝ) / 4) ≤ (3 : ℝ) ^ (-2 * e * (n : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [he, Nat.cast_nonneg (α := ℝ) n]
    have hpow₂ : (3 : ℝ) ^ (-(N : ℝ) / 48) ≤ (3 : ℝ) ^ (-2 * e * (n : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [hN₂, he', Nat.cast_nonneg (α := ℝ) n]
    have hsq := finiteCutoff_defect_sq_le_coarse_add_fine Q (F ω) s₀ N
      (mul_nonneg hA₁.le (by positivity)) hcoarse
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
    have hparts := finiteCutoff_scaled_blocks_le_ellipticity Q (F ω) s₀
      (s := 1 / 48) (by norm_num)
    have hZ₀ : 0 ≤ Z Q ω := hparts.1.trans hparts.2.1
    have hsq' := hsq.trans (add_le_add (mul_le_mul_of_nonneg_left hpow₁ hA₁.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left hpow₂ hR) hZQ hZ₀ (by positivity)))
    refine hsq'.trans_eq ?_
    change _ = (D * (3 : ℝ) ^ (-e * (n : ℝ))) ^ 2
    rw [mul_pow, Real.sq_sqrt (add_nonneg hA₁.le (mul_nonneg hR hM.le)), ← Real.rpow_two,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    rw [show -e * (n : ℝ) * 2 = -2 * e * (n : ℝ) by ring]
    ring
  -- The probability is estimated by summing the parent, intermediate and
  -- coarse-cube events before absorbing the number of tiles.
  let X := Real.exp (-a * (3 : ℝ) ^ (b * (n : ℝ)))
  have hX : 0 ≤ X := (Real.exp_pos _).le
  have hrate {a' b' : ℝ} (ha' : a ≤ a') (hb' : b * (n : ℝ) ≤ b') :
      Real.exp (-a' * (3 : ℝ) ^ b') ≤ X := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul ha' (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb')
      (Real.rpow_nonneg (by norm_num) _) (ha.le.trans ha')
  have hn₀ := Nat.cast_nonneg (α := ℝ) n
  have hbc : b ≤ c₁ / 4 := min_le_left _ _
  have hac : a ≤ c₁ := min_le_left _ _
  have h₁ : P.toMeasure.real E₁ ≤ C₁ * X := by
    exact (htail hP hκ ν s₀ hm Q n hr).trans (mul_le_mul_of_nonneg_left
      (hrate hac (mul_le_mul_of_nonneg_right (hbc.trans (by linarith)) hn₀)) hC₁.le)
  have h₂ (T : TriadicCube d) (hT : T ∈ S) : P.toMeasure.real (E₂ T) ≤ C₁ * X := by
    have hsr := hscale le_rfl hT
    rw [Nat.sub_self, Nat.cast_zero, sub_zero] at hsr
    have hTr : T.scale - (t : ℤ) = r := by omega
    exact (htail hP hκ ν s₀ hm T t hTr).trans (mul_le_mul_of_nonneg_left
      (hrate hac (by nlinarith only [hbc, ht₄, hc₁, hn₀])) hC₁.le)
  have h₃ (j : ℕ) (hj : j ∈ I) (T : TriadicCube d) (hT : T ∈ descendantsAtDepth Q j) :
      P.toMeasure.real (E₃ j T) ≤ Real.exp 1 * X := by
    have hj' := hjk hj
    have hS' := hscale hj' hT
    have hr' : r ≤ T.scale - ((k - j : ℕ) : ℤ) := by omega
    have ht' : T.scale - ((k - j : ℕ) : ℤ) - r = (t : ℤ) := by omega
    have hh := htrunc hP hκ ν T (k - j) hr' (α := α)
    dsimp only at hh
    rw [hS', show r + (t : ℤ) - r = (t : ℤ) by omega, Int.cast_natCast] at hh
    have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have hj₂ : 2 * (j : ℝ) < (n : ℝ) := by
      have hp := Finset.mem_range.mp hj
      dsimp only [N] at hp
      exact_mod_cast (show 2 * j < n by omega)
    have hdiff : ((k - j : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hj', Nat.cast_sub ht₁]
    have hexp : (d : ℝ) * ((k - j : ℕ) : ℝ) - 2 * α * (t : ℝ) ≥
        b * (n : ℝ) + (-(d : ℝ) - 2 * α) := by
      rw [hdiff]
      have hpre : (n : ℝ) / 4 - 1 ≤ (n : ℝ) - (t : ℝ) - (j : ℝ) := by linarith only [hj₂, ht₅]
      have hx := mul_le_mul_of_nonneg_left hpre (Nat.cast_nonneg (α := ℝ) d)
      have hy := mul_le_mul_of_nonneg_left ht₅ (show 0 ≤ 2 * α by positivity)
      have hz := mul_le_mul_of_nonneg_right (min_le_right (c₁ / 4) (1 / 8 : ℝ)) hn₀
      nlinarith only [hx, hy, hz, mul_nonneg (sub_nonneg.mpr hd) hn₀,
        mul_nonneg (sub_nonneg.mpr hα') hn₀]
    have he' : Real.exp (-c₂ * (3 : ℝ) ^ ((d : ℝ) * ((k - j : ℕ) : ℝ) - 2 * α * (t : ℝ))) ≤ X := by
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (neg_nonpos.mpr hc₂.le))).trans ?_
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), mul_left_comm, mul_comm ((3 : ℝ) ^ (_ * _))]
      simpa only [neg_mul] using hrate (min_le_right c₁ (c₂ * (3 : ℝ) ^ (-(d : ℝ) - 2 * α)))
        (b' := b * (n : ℝ)) le_rfl
    exact hh.trans (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le)
  have hcount {j : ℕ} (hj : j ≤ n) : ((descendantsAtDepth Q j).card : ℝ) ≤
      (3 : ℝ) ^ ((d : ℝ) * (n : ℝ)) := by
    rw [finiteCutoff_descendants_card_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (Nat.cast_nonneg _))
  have hI : (I.card : ℝ) ≤ (3 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    have hNle : N ≤ n + 1 := by dsimp only [N]; omega
    exact_mod_cast (show I.card ≤ 3 ^ n by
      rw [Finset.card_range]
      exact hNle.trans (finiteCutoff_succ_le_three_pow n))
  have h₄ := (finiteCutoff_union_le_count S E₂ h₂).trans
    (mul_le_mul_of_nonneg_right (hcount (Nat.sub_le n t)) (mul_nonneg hC₁.le hX))
  have h₅ : P.toMeasure.real (⋃ j ∈ I, ⋃ T ∈ descendantsAtDepth Q j, E₃ j T) ≤
      (3 : ℝ) ^ (n : ℝ) * ((3 : ℝ) ^ ((d : ℝ) * (n : ℝ)) * (Real.exp 1 * X)) := by
    refine (finiteCutoff_union_le_count I _ ?_).trans (mul_le_mul_of_nonneg_right hI (by positivity))
    intro j hj
    exact (finiteCutoff_union_le_count (descendantsAtDepth Q j) (E₃ j) (h₃ j hj)).trans
      (mul_le_mul_of_nonneg_right (hcount ((hjk hj).trans (Nat.sub_le _ _))) (by positivity))
  have hden : 1 ≤ (3 : ℝ) ^ ((d : ℝ) * (n : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
  have hden' : 1 ≤ (3 : ℝ) ^ (n : ℝ) := Real.one_le_rpow (by norm_num) hn₀
  have hco : P.toMeasure.real E ≤
      (2 * C₁ + Real.exp 1) * ((3 : ℝ) ^ (((d : ℝ) + 1) * (n : ℝ)) * X) := by
    change P.toMeasure.real ((E₁ ∪ (⋃ T ∈ S, E₂ T)) ∪ _) ≤ _
    refine (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h₁ h₄)) h₅ |>.trans ?_)
    have hx := mul_le_mul_of_nonneg_right hden (mul_nonneg hC₁.le hX)
    have hy := mul_le_mul_of_nonneg_right hden' (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3)
      ((d : ℝ) * (n : ℝ))) (mul_nonneg hC₁.le hX))
    simp only [add_mul ((d : ℝ)) 1 (n : ℝ), Real.rpow_add (by norm_num : (0 : ℝ) < 3), one_mul]
    linarith only [hx, hy]
  refine (measureReal_mono (fun ω hw => by
    by_contra hb
    exact (not_lt_of_ge (hpoint ω hb)) hw)).trans (hco.trans ?_)
  refine (mul_le_mul_of_nonneg_left (hAbsorb n) (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hn₀)) (by positivity) (by positivity)

end SpontaneousStochasticity.Defect
