module

public import SpontaneousStochasticity.Holderlocal.TileLoad
import SpontaneousStochasticity.Holderlocal.ClosedRepresentative
import SpontaneousStochasticity.Holderlocal.GridPatch

/-! # The uniform local estimate from the common finite-depth event -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory CutoffRegularity
open Algsuperdiff.Section4.Support SpontaneousStochasticity.Classical
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem real_holderTileDepthFactor_bound (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg : ℝ) (m : ℤ) (z : Vec d) (ω : ShellSequence d)
    (hfin : ∀ k : HolderTiles d m, localCutoffDepth hP ν (1 - Creg * Real.sqrt gamma)
      Creg m m (holderTileCenter z k) ω ≠ ⊤)
    (k : HolderTiles d m) (N : ℕ)
    (hN : localCutoffDepth hP ν (1 - Creg * Real.sqrt gamma) Creg m m
      (holderTileCenter z k) ω = (N : ℕ∞)) :
    (3 : ℝ) ^ ((Creg * Real.sqrt gamma) * (N : ℝ)) ≤
      (holderTileDepthFactor hP ν Creg m z ω).toReal := by
  let β := Creg * Real.sqrt gamma
  let g (k : HolderTiles d m) := ENNReal.ofReal ((3 : ℝ) ^
    (β * ((localCutoffDepth hP ν (1 - β) Creg m m (holderTileCenter z k) ω).toNat : ℝ)))
  have he : holderTileDepthFactor hP ν Creg m z ω = ⨆ k : HolderTiles d m, g k := by
    unfold holderTileDepthFactor
    exact iSup_congr (fun k => ite_eq_right (hfin k))
  have hne : Nonempty (HolderTiles d m) := Fintype.card_pos_iff.mp
    (by rw [holderTiles_card]; positivity)
  have ht : holderTileDepthFactor hP ν Creg m z ω ≠ ⊤ := by
    rw [he]
    obtain ⟨i, hi⟩ := Finite.ciSup_mem g
    rw [← hi]
    exact ENNReal.ofReal_ne_top
  have hh : ENNReal.ofReal ((3 : ℝ) ^ (β * (N : ℝ))) ≤ holderTileDepthFactor hP ν Creg m z ω := by
    rw [he]
    refine le_iSup_of_le k ?_
    dsimp only [g]
    rw [hN, ENat.toNat_natCast]
  have hreal := ENNReal.toReal_mono ht hh
  rwa [ENNReal.toReal_ofReal (by positivity)] at hreal

variable [NeZero d]

/-- The Hölder estimate on the inner cube obtained from all the parent
tests. The representative agrees almost everywhere with the weak solution. -/
theorem holderlocal_patch_estimate (hP : ShellLaw d gamma cstar P)
    (hg : 0 < gamma) (ω : OmegaReg d gamma) (ν : {v : ℝ // 0 < v})
    (m : ℤ) (z : Vec d) {Creg : ℝ} (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt gamma ≤ 1 / 4)
    (hfin : ∀ k : HolderTiles d m, localCutoffDepth hP ν (1 - Creg * Real.sqrt gamma)
      Creg m m (holderTileCenter z k) ω.1 ≠ ⊤)
    (sign : Bool) (F : Vec d → Vec d)
    (f : H1Function (openCube z ((3 : ℝ) ^ (m + 2))))
    (hf : IsDivFormWeakSolutionOn (holderlocalSignedCoeff m (m + 2) z ν sign ω.1) _ f F)
    (hF : Pairing.pairingHolderSeminormOn (openCube z ((3 : ℝ) ^ (m + 2)))
      (1 - Creg * Real.sqrt gamma) (HilbertVec.ofVec ∘ F) < ⊤) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let β := Creg * Real.sqrt gamma
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    let K := Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F)
    let X := (holderTileDepthFactor hP ν Creg m z ω.1).toReal
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] f.toFun ∧
      ∀ x ∈ V, ∀ y ∈ V,
        (3 : ℝ) ^ (-β * (m : ℝ)) * |v x - v y| ≤
          (8 * (d : ℝ) + 1) * Creg * X *
            ((3 : ℝ) ^ d * (3 : ℝ) ^ (-m) * normalizedCubeOscillation U f.toFun +
              (d : ℝ) * s⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ)) * K.toReal) *
            euclideanDist x y ^ (1 - β) := by
  classical
  intro U V β s K X
  have hβ₀ : 0 ≤ β := mul_nonneg hC (Real.sqrt_nonneg _)
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  let A := (3 : ℝ) ^ d * normalizedCubeOscillation U f.toFun +
    (d : ℝ) * s⁻¹ * (3 : ℝ) ^ ((2 - β) * (m : ℝ)) * K.toReal
  let H := Creg * X * A / (3 : ℝ) ^ ((1 - β) * (m : ℝ))
  have hA : 0 ≤ A := by dsimp [A, normalizedCubeOscillation, normalizedL2On]; positivity
  have hH : 0 ≤ H := by dsimp [H, X]; positivity
  have ht (i : Fin d → Fin 9) :
      ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (holderGridOpen m z i)] f.toFun ∧
        ContinuousOn v (closure (holderGridOpen m z i)) ∧
        ∀ x ∈ closure (holderGridOpen m z i), ∀ y ∈ closure (holderGridOpen m z i),
          |v x - v y| ≤ H * euclideanDist x y ^ (1 - β) := by
    let k := holderGridTile m i
    let y := holderTileCenter z k
    let Q := openCube y ((3 : ℝ) ^ m)
    let N := (localCutoffDepth hP ν (1 - β) Creg m m y ω.1).toNat
    have hN : localCutoffDepth hP ν (1 - β) Creg m m y ω.1 = (N : ℕ∞) :=
      (ENat.natCast_toNat (hfin k)).symm
    have hload := holderlocal_half_load_on_parent k hβ₀ hβ F hF
    dsimp only at hload
    have hloadFin := hload.trans_lt ENNReal.ofReal_lt_top
    have hloadReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hload
    rw [ENNReal.toReal_ofReal (by positivity)] at hloadReal
    have hdatum : Holdercut.holdercutEstimateDatum m y s f.toFun F ≤ A := by
      unfold Holdercut.holdercutEstimateDatum
      apply add_le_add (holderlocal_oscillation_on_parent k f)
      refine (mul_le_mul_of_nonneg_left hloadReal (by positivity :
        0 ≤ s⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2))).trans_eq ?_
      rw [show (2 - β) * (m : ℝ) = 3 * (m : ℝ) / 2 + (1 / 2 - β) * (m : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      ring
    obtain ⟨w, hw, hwbound⟩ := holderlocal_depth_on_tile hP hg ω ν m z (1 - β) Creg k N hN
      sign F hloadFin f hf
    have hdepth := real_holderTileDepthFactor_bound hP ν Creg m z ω.1 hfin k N hN
    have hbound (x : Vec d) (hx : x ∈ holderGridOpen m z i)
        (y' : Vec d) (hy : y' ∈ holderGridOpen m z i) :
        |w x - w y'| ≤ H * euclideanDist x y' ^ (1 - β) := by
      have hh := hwbound x hx y' hy
      rw [show 1 - (1 - β) = β by ring] at hh
      dsimp only [H]
      rw [div_mul_eq_mul_div]
      refine (le_div_iff₀ (by positivity : 0 < (3 : ℝ) ^ ((1 - β) * (m : ℝ)))).mpr ?_
      rw [mul_comm |w x - w y'|]
      refine hh.trans ?_
      have hs' := mul_le_mul_of_nonneg_left hdepth hC
      have hA' := mul_le_mul hs' hdatum (by
        dsimp [Holdercut.holdercutEstimateDatum, normalizedCubeOscillation, normalizedL2On]; positivity)
        (mul_nonneg hC ENNReal.toReal_nonneg)
      exact mul_le_mul_of_nonneg_right hA' (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
    obtain ⟨v, hv, hc, hclosure⟩ := exists_closed_holderlocal_representative
      (show 0 < 1 - β by linarith) hH hbound
    have hopen : MeasurableSet (holderGridOpen m z i) := by
      unfold holderGridOpen
      rw [openCube_eq_supBall _ (by positivity)]
      exact Metric.isOpen_ball.measurableSet
    have hae : v =ᵐ[volume.restrict (holderGridOpen m z i)] w :=
      (ae_restrict_mem hopen).mono (fun x hx => hv hx)
    exact ⟨v, hae.trans hw, hc, hclosure⟩
  choose v hv hc hlocal using ht
  obtain ⟨g, hg', _, hglob⟩ := holderlocal_patch_closed_tiles f v hc hv
    (show 3 / 4 ≤ 1 - β by linarith) (sub_le_self 1 hβ₀) hH hlocal
  refine ⟨g, hg', fun x hx y hy => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hglob x hx y hy) (by positivity)).trans_eq ?_
  have hscale : (3 : ℝ) ^ (-β * (m : ℝ)) / (3 : ℝ) ^ ((1 - β) * (m : ℝ)) =
      (3 : ℝ) ^ (-m) := by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 3), ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hscale' : (3 : ℝ) ^ (-m) * (3 : ℝ) ^ ((2 - β) * (m : ℝ)) =
      (3 : ℝ) ^ ((1 - β) * (m : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    push_cast
    ring
  change _ = (8 * (d : ℝ) + 1) * Creg * X * _ * _
  dsimp only [H]
  rw [show (3 : ℝ) ^ (-β * (m : ℝ)) * ((8 * (d : ℝ) + 1) *
      (Creg * X * A / (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * euclideanDist x y ^ (1 - β)) =
      (8 * (d : ℝ) + 1) * Creg * X *
        (((3 : ℝ) ^ (-β * (m : ℝ)) / (3 : ℝ) ^ ((1 - β) * (m : ℝ))) * A) *
        euclideanDist x y ^ (1 - β) by ring,
    hscale]
  dsimp only [A]
  rw [mul_add, show (3 : ℝ) ^ (-m) * ((d : ℝ) * s⁻¹ *
    (3 : ℝ) ^ ((2 - β) * (m : ℝ)) * K.toReal) =
    (d : ℝ) * s⁻¹ * ((3 : ℝ) ^ (-m) * (3 : ℝ) ^ ((2 - β) * (m : ℝ))) * K.toReal by ring,
    hscale']
  ring

end SpontaneousStochasticity.Holderlocal
