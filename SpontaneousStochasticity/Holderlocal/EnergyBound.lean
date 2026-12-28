module

public import SpontaneousStochasticity.Holderlocal.TileDepth
public import SpontaneousStochasticity.CoarseObservables.CubeCoefficients
public import SpontaneousStochasticity.CoarseObservables.UniformAggregates
public import Homogenization.Book.Ch02.Theorems.HomogenizationError.ResponseBounds
public import SpontaneousStochasticity.CoarseObservables.DefectContinuity
public import Homogenization.Geometry.Translation
public import SpontaneousStochasticity.CoarseObservables.Annealed
public import SpontaneousStochasticity.Holderlocal.TileEstimate
public import Homogenization.Deterministic.MultiscaleQuantities
public import SpontaneousStochasticity.Classical.CampanatoAverages
public import SpontaneousStochasticity.Holderlocal.PatchEstimate

/-! # The energy form of the local Hölder estimate -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open SpontaneousStochasticity.Classical CutoffRegularity
open scoped ENNReal

private theorem scaled_holder_potential_le {d : ℕ} {V : Set (Vec d)} {f : Vec d → ℝ}
    {α D B : ℝ} (hD : 0 < D)
    (h : ∀ x ∈ V, ∀ y ∈ V, D * |f x - f y| ≤ B * euclideanDist x y ^ α) :
    ENNReal.ofReal D * Pairing.pairingHolderSeminormOn V α f ≤ ENNReal.ofReal B := by
  have hh : Pairing.pairingHolderSeminormOn V α f ≤ ENNReal.ofReal (B / D) := by
    refine iSup_le (fun x => iSup_le (fun hx => iSup_le (fun y => iSup_le (fun hy =>
      iSup_le (fun hxy => ENNReal.ofReal_le_ofReal ?_)))))
    rw [Real.norm_eq_abs]
    have ht : 0 < euclideanDist x y := by
      rw [euclideanDist_eq_norm_sub_ofVec]
      have h := (HilbertVec.continuousLinearEquivVec d).symm.injective
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hxy (h he)))
    have hp : 0 < euclideanDist x y ^ α := Real.rpow_pos_of_pos ht _
    apply (div_le_div_iff₀ hp hD).mpr
    rw [mul_comm |f x - f y|]
    exact h x hx y hy
  exact (mul_le_mul' le_rfl hh).trans_eq (by
    rw [← ENNReal.ofReal_mul hD.le, ← mul_div_assoc, mul_comm D B, mul_div_cancel_right₀ _ hD.ne'])

private theorem holderlocal_pair_algebra {D C₀ n Y L E B O : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C₀) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hO : O ≤ C₀ * (Real.sqrt L * E + L * B)) :
    n * Y * (D * O + D * B) + B ≤
      (n * (D * C₀ + D + 1)) * Y * Real.sqrt L * E +
      (n * (D * C₀ + D + 1)) * Y * (1 + L) * B := by
  have hnY : 1 ≤ n * Y := by nlinarith only [hn, hY, mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hY)]
  have hnr : 0 ≤ n * Y := zero_le_one.trans hnY
  calc
    _ ≤ n * Y * (D * (C₀ * (Real.sqrt L * E + L * B)) + D * B) + B :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hO hD) le_rfl) hnr) le_rfl
    _ ≤ n * Y * (D * (C₀ * (Real.sqrt L * E + L * B)) + D * B) + n * Y * B :=
      add_le_add le_rfl (le_mul_of_one_le_left hB hnY)
    _ = n * Y * ((D * C₀) * (Real.sqrt L * E) + ((D * C₀) * L + D + 1) * B) := by ring
    _ ≤ n * Y * ((D * C₀ + D + 1) * (Real.sqrt L * E) +
        ((D * C₀ + D + 1) * (1 + L)) * B) := by
      apply mul_le_mul_of_nonneg_left _ hnr
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith only [hD]) (mul_nonneg (Real.sqrt_nonneg _) hE)
      · exact mul_le_mul_of_nonneg_right (by
          nlinarith only [mul_nonneg hD hC, mul_nonneg hD hL, hL]) hB
    _ = _ := by ring

private theorem holderlocal_depth_factor_real {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (Creg : ℝ) (hCreg : 0 ≤ Creg)
    (ω : ShellSequence d) (hN : ∀ k : HolderTiles d m,
      localCutoffDepth hP ν (1 - Creg * Real.sqrt γ) Creg m m (holderTileCenter z k) ω ≠ ⊤) :
    let X := holderTileDepthFactor hP ν Creg m z ω
    X ≠ ⊤ ∧ 1 ≤ X.toReal := by
  classical
  intro X
  have hn : Nonempty (HolderTiles d m) := Fintype.card_pos_iff.mp
    (by rw [holderTiles_card]; positivity)
  let β := Creg * Real.sqrt γ
  let E (k : HolderTiles d m) := ENNReal.ofReal ((3 : ℝ) ^
    (β * ((localCutoffDepth hP ν (1 - β) Creg m m (holderTileCenter z k) ω).toNat : ℝ)))
  have he : X = ⨆ k : HolderTiles d m, E k := iSup_congr (fun k => ite_eq_right (hN k))
  obtain ⟨k, hk⟩ := Finite.ciSup_mem E
  rw [he, ← hk]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  dsimp only [E]
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (mul_nonneg hCreg (Real.sqrt_nonneg _)) (by positivity))

end SpontaneousStochasticity.Holderlocal
