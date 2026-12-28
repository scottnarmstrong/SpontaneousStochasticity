module

public import SpontaneousStochasticity.Defect.CutoffTiles
import SpontaneousStochasticity.Defect.CoarseSubadditivity
import SpontaneousStochasticity.Defect.CubeObservables
import SpontaneousStochasticity.Defect.TailConcentration

/-! # The two coarse-scale block tails above the cutoff -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory
open CoarseObservables (relativeCoarseEllipticity)

private theorem finiteCutoff_scaled_block_le_average {d : ℕ} (Q : TriadicCube d)
    (j : ℕ) {c : ℝ} (hc : 0 ≤ c) (X : TriadicCube d → ℝ)
    {x : ℝ} (hx : x ≤ descendantsAverage Q j X) :
    c * x ≤ descendantsAverage Q j (fun R => c * X R) := by
  have he : c * descendantsAverage Q j X = descendantsAverage Q j (fun R => c * X R) := by
    dsimp only [descendantsAverage]
    rw [← Finset.mul_sum, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hx hc).trans_eq he

/-- At every coarse tile, either normalized block can exceed (2 A₀ + 1)
only with the finite-range averaging tail. The constants precede the
coefficient law and the choice of cube. -/
theorem finiteCutoff_coarse_tile_tail {d : ℕ} [NeZero d] {A₀ ι : ℝ} (hA : 1 ≤ A₀)
    (hι : 1 ≤ ι) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
      {κ : ShellSequence d → Vec d → Mat d} {r : ℤ}
      (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
      (ν : {v : ℝ // 0 < v}) (s₀ : {v : ℝ // 0 < v})
      (_hm : ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => relativeCoarseEllipticity (originCube d r)
          (finiteRangeCoeffFamily hκ ν ω) (1 / 64) s₀) (ENNReal.ofReal p) P.toMeasure ≤
            ENNReal.ofReal (A₀ * p ^ ι))
      (Q : TriadicCube d) (j : ℕ), Q.scale - (j : ℤ) = r →
      let F := finiteRangeCoeffFamily hκ ν
      let U := fun R ω => (s₀ : ℝ)⁻¹ * coarseBMatrixNorm R (F ω)
      let L := fun R ω => (s₀ : ℝ) * coarseSigmaStarInvMatrixNorm R (F ω)
      P.toMeasure.real {ω | 2 * A₀ + 1 < U Q ω ∨ 2 * A₀ + 1 < L Q ω} ≤
        (2 * Real.exp 1) * Real.exp (-c * (3 : ℝ) ^ ((d : ℝ) * (j : ℝ) / (2 * ι))) := by
  have hAp := zero_lt_one.trans_le hA
  have hιp := zero_lt_one.trans_le hι
  have hσ := one_div_pos.mpr hιp
  have hσ₂ : 1 / ι ≤ 2 := (div_le_one hιp).mpr hι |>.trans (by norm_num)
  obtain ⟨B, hB, htail⟩ := finiteCutoff_colored_average_tail (d := d) hσ hσ₂
    (show 0 < Real.exp 1 * A₀ from mul_pos (Real.exp_pos _) hAp)
  let c := ((A₀ + 1) / B) ^ (1 / ι)
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos (by linarith) hB) _
  refine ⟨c, hc, ?_⟩
  intro γ cstar P hP κ r hκ ν s₀ hm Q j hr F U L
  let T := descendantsAtDepth Q j
  have hT (R : TriadicCube d) (hR : R ∈ T) : R.scale = r :=
    (scale_eq_sub_of_mem_descendantsAtDepth hR).trans hr
  have hdata (R : TriadicCube d) (hR : R ∈ T) :=
    finiteCutoff_cutoff_tile_bounds hP hκ ν s₀ r hAp hιp hm R (hT R hR)
  have hUlocal (R : TriadicCube d) (_ : R ∈ T) : ∃ Y : ShellSequence d → ℝ,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧
        U R =ᵐ[P.toMeasure] Y := by
    obtain ⟨Y, _, hY, _, he, _⟩ := finiteCutoff_exists_local_coarse_blocks hκ ν R
    exact ⟨fun ω => (s₀ : ℝ)⁻¹ * Y ω, hY.const_mul _, he.mono (fun _ hw => congrArg _ hw)⟩
  have hLlocal (R : TriadicCube d) (_ : R ∈ T) : ∃ Y : ShellSequence d → ℝ,
      @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧
        L R =ᵐ[P.toMeasure] Y := by
    obtain ⟨_, Y, _, hY, _, he⟩ := finiteCutoff_exists_local_coarse_blocks hκ ν R
    exact ⟨fun ω => (s₀ : ℝ) * Y ω, hY.const_mul _, he.mono (fun _ hw => congrArg _ hw)⟩
  have hhalves (ω : ShellSequence d) := finiteCutoff_coarse_blocks_le_tile_average Q (F ω) j
  have hUavg (ω : ShellSequence d) : U Q ω ≤ descendantsAverage Q j (fun R => U R ω) :=
    finiteCutoff_scaled_block_le_average Q j (inv_nonneg.mpr s₀.2.le) _ (hhalves ω).1
  have hLavg (ω : ShellSequence d) : L Q ω ≤ descendantsAverage Q j (fun R => L R ω) :=
    finiteCutoff_scaled_block_le_average Q j s₀.2.le _ (hhalves ω).2
  have hu : 0 ≤ A₀ + 1 := by linarith
  have hmain (X : TriadicCube d → ShellSequence d → ℝ)
      (hlocal : ∀ R ∈ T, ∃ Y : ShellSequence d → ℝ,
        @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet R)) _ Y ∧
          X R =ᵐ[P.toMeasure] Y)
      (hΓ : ∀ R ∈ T, IsBigO P.toMeasure (gammaSigma (1 / ι)) (X R) (Real.exp 1 * A₀))
      (hmX : ∀ R ∈ T, ∫ ω, X R ω ∂P.toMeasure ≤ A₀)
      (havg : ∀ ω, X Q ω ≤ descendantsAverage Q j (fun R => X R ω)) :
      P.toMeasure.real {ω | 2 * A₀ + 1 < X Q ω} ≤
        Real.exp 1 * Real.exp (-c * (3 : ℝ) ^ ((d : ℝ) * (j : ℝ) / (2 * ι))) := by
    have h := htail hκ (le_refl r) T hT (descendantsAtDepth_nonempty Q j) X hlocal hΓ hu hmX
    have hsubset :
        {ω | 2 * A₀ + 1 < X Q ω} ⊆ {ω | A₀ + (A₀ + 1) < descendantsAverage Q j (fun R => X R ω)} := by
      intro ω hω
      have hh := lt_of_lt_of_le hω (havg ω)
      exact (show A₀ + (A₀ + 1) = 2 * A₀ + 1 by ring) ▸ hh
    refine (measureReal_mono hsubset).trans (h.trans_eq ?_)
    congr 2
    have hcard : (T.card : ℝ) = (3 : ℝ) ^ ((d : ℝ) * (j : ℝ)) := by
      dsimp only [T]
      rw [descendantsAtDepth_card, ← pow_mul, Nat.cast_pow, ← Real.rpow_natCast,
        Nat.cast_mul, Nat.cast_ofNat]
    rw [hcard, ← div_mul_eq_mul_div, Real.mul_rpow (div_nonneg hu hB.le) (Real.sqrt_nonneg _)]
    rw [neg_mul]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hUnion : {ω | 2 * A₀ + 1 < U Q ω ∨ 2 * A₀ + 1 < L Q ω} =
    {ω | 2 * A₀ + 1 < U Q ω} ∪ {ω | 2 * A₀ + 1 < L Q ω} := rfl
  rw [hUnion]
  have h₁ := hmain U hUlocal (fun R hR => (hdata R hR).2.2.1)
    (fun R hR => (hdata R hR).2.2.2.1) hUavg
  have h₂ := hmain L hLlocal (fun R hR => (hdata R hR).2.2.2.2.1)
    (fun R hR => (hdata R hR).2.2.2.2.2) hLavg
  exact (measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end SpontaneousStochasticity.Defect
