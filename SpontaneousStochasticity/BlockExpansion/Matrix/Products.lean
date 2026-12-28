module

public import SpontaneousStochasticity.BlockExpansion.Matrix.Control
public import SpontaneousStochasticity.BlockExpansion.Matrix.Moments
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.LocalBlock.PairingLinear
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Pairing.Law
import SpontaneousStochasticity.Deductions.Mixed.Main
import SpontaneousStochasticity.Deductions.Flux.Cutoff
import SpontaneousStochasticity.Interfaces.Dirmean
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Lindelof
import SpontaneousStochasticity.Dirmean.StationaryAverage
import SpontaneousStochasticity.Dirmean.MixedMean
import SpontaneousStochasticity.Dirmean.BumpAverage
import SpontaneousStochasticity.Dirmean.PatchTest
import Mathlib.MeasureTheory.Function.Holder

/-! # Localized affine products and differences of products -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open PairingScaling

variable {m : ℤ} {ν : Set.Ioi (0 : ℝ)} {R B : ℝ} {χ : Vec d → ℝ}

theorem unit_basis (i : Fin d) : vecNorm (basisVec i) = 1 := by
  rw [← Real.sqrt_sq (vecNorm_nonneg _), vecNorm_sq_eq_vecNormSq, vecNormSq_basisVec,
    Real.sqrt_one]

noncomputable abbrev weighted (m : ℤ) (ν s : ℝ) (χ : Vec d → ℝ) (g h : Vec d → Vec d) :=
  (ν/s) * volumeAverage (cube (0 : Vec d) m) (fun x => χ x * vecDot (g x) (h x))

noncomputable abbrev score (hP : ShellLaw d γ cstar P) (R : ℝ) (m : ℤ)
    (ν : Set.Ioi (0 : ℝ)) (ω : ShellSequence d) := (localPairingRandomScore hP R m ν 0 ω).toReal

theorem score_bound (hP : ShellLaw d γ cstar P)
    (hm : @Measurable _ _ (Shell.lowerSigma m (cube (0 : Vec d) (m+1))) _
      (localPairingRandomScore hP R m ν 0))
    (h : (∫⁻ ω, (localPairingRandomScore hP R m ν 0 ω) ^ 4 ∂P.toMeasure) ^ (1/4 : ℝ) =
      localPairingFourthMoment hP R m ν)
    (hf : localPairingFourthMoment hP R m ν < ∞) :
    Bound P 4 (localPairingFourthMoment hP R m ν).toReal (score hP R m ν) := by
  have hm' := hm.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  apply (Bound.real ENNReal.toReal_nonneg (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    (Z := localPairingRandomScore hP R m ν 0) (A := (localPairingFourthMoment hP R m ν).toReal)
    (P := P) ?_).1
  rw [ENNReal.ofReal_toReal hf.ne, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num)
    (by norm_num) hm'.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simpa only [enorm_eq_self, ENNReal.rpow_ofNat] using h.le

private theorem bump_support (hχ : isDirichletCellBump m B χ) :
    tsupport χ ⊆ cube (0 : Vec d) m := by
  intro x hx i hi
  have hh := hχ.2.2.1 hx i hi
  change 0 - (2/3*(3 : ℝ)^m)/2 < x i ∧ x i < 0 + (2/3*(3 : ℝ)^m)/2 at hh
  change 0 - (3 : ℝ)^m/2 < x i ∧ x i < 0 + (3 : ℝ)^m/2
  have hm : 0 < (3 : ℝ)^m := by positivity
  constructor <;> linarith

theorem product_bound (hP : ShellLaw d γ cstar P)
    (hβ : 0 ≤ R * Real.sqrt γ) (hβ' : R * Real.sqrt γ < 1/2)
    (hB : 0 ≤ B) (hχ : isDirichletCellBump m B χ)
    {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ)
    {u v : H1Function (cube (0 : Vec d) (m+2))} {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hu : Controlled m 0 (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν)
      (coeff ν m false ω) u X)
    (hv : Controlled m 0 (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν)
      (coeff ν m true ω) v Y) :
    |weighted m ν (effectiveDiffusivity P hP m ν) χ u.grad v.grad| ≤
      B * (X*Y) * score hP R m ν ω := by
  let s := effectiveDiffusivity P hP m ν
  obtain ⟨hu,a,_,ha,hx'⟩ := hu
  obtain ⟨hv,b,_,hb,hy'⟩ := hv
  rw [← transpose_coeff] at hv
  have ht : pairingTestSize m χ ≤ ENNReal.ofReal B := by
    unfold pairingTestSize
    simp_rw [euclideanNorm_eq_norm_ofVec]
    exact hχ.2.2.2.2.2
  have H := Dirmean.dirichlet_abs_local_pairing_le hP R hβ hβ' ν m 0 ⟨ω,hω⟩ u v
    hu hv χ a b (hχ.1.of_le (by simp)) hχ.2.1 (bump_support hχ)
    (ht.trans_lt ENNReal.ofReal_lt_top) ha hb
    (hx'.trans_lt ENNReal.ofReal_lt_top) (hy'.trans_lt ENNReal.ofReal_lt_top)
  have hs : 0 < s.1 := s.2
  have hsc := localPairingRandomScore_lt_top hP R hβ hβ' m ν 0 ω
  have he := H.trans (mul_le_mul_left (mul_le_mul' (mul_le_mul'
    (mul_le_mul_left ht _) hx') hy') _)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hsc.ne) he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hx, ENNReal.toReal_ofReal hy,
    ENNReal.toReal_ofReal (show 0 ≤ (effectiveDiffusivity P hP m ν : ℝ) from hs.le)] at hh
  let z := volumeAverage (cube (0 : Vec d) m) (fun x => χ x * vecDot (u.grad x) (v.grad x))
  have hz : |ν.1 * z| ≤ B * s.1 * X * Y * score hP R m ν ω := by
    unfold z volumeAverage
    rw [← mul_assoc]
    exact hh
  change |ν.1 / s.1 * z| ≤ _
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact hz.trans_eq (by ring)

/-- Basis entries use the same local constants for every choice of representatives. -/
theorem entries [NeZero d] (hγ : 0 < γ) (hP : ShellLaw d γ cstar P)
    (ν : Set.Ioi (0 : ℝ)) (hχ : isDirichletCellBump (m+0) B χ)
    (K : ShellSequence d → ℝ)
    (hk : ∀ᵐ ω ∂P.toMeasure, ∀ b p (u : H1Function (cube (0 : Vec d) (m+2))),
      isDirichletCellPotential _ (coeff ν m b ω) p u →
      Controlled m 0 (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν)
        (coeff ν m b ω) u (K ω * vecNorm p)) :
    let s := effectiveDiffusivity P hP m ν
    let M := LocalBlock.localBlock_cellMatrix m 0 ν s B χ hχ
    let Q := cube (0 : Vec d) (m+2)
    let β := R * Real.sqrt γ
    ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ ∧ ∀ i j : Fin d, ∃ u v : H1Function Q,
      isDirichletCellPotential Q (coeff ν m false ω) (basisVec i) u ∧
      isDirichletCellPotential Q (coeff ν m true ω) (basisVec j) v ∧
      Controlled m 0 β s (coeff ν m false ω) u (K ω) ∧
      Controlled m 0 β s (coeff ν m true ω) v (K ω) ∧
      M ω i j = weighted m ν s χ u.grad v.grad := by
  intro s M Q β
  have hr : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hr,hk,bilinear hγ hP m ν s B χ hχ 0] with ω hω h he
  refine ⟨hω,fun i j => ?_⟩
  have hex (b : Bool) (k : Fin d) : ∃ w : H1Function Q,
      isDirichletCellPotential Q (coeff ν m b ω) (basisVec k) w ∧
      Controlled m 0 β s (coeff ν m b ω) w (K ω) := by
    obtain ⟨_,ha⟩ := elliptic hP ν m (m+2) 0 ω b
    obtain ⟨l,w,hl,hg,ht,hw,_⟩ := Affine.affine_dirichlet_value_has_lift ν.2 ha (basisVec k)
    have hpot : isDirichletCellPotential Q (coeff ν m b ω) (basisVec k) w :=
      ⟨⟨l,hl,hg,ht⟩,hw⟩
    exact ⟨w,hpot,by simpa only [unit_basis, mul_one] using h b _ w hpot⟩
  obtain ⟨u,hu,hu'⟩ := hex false i
  obtain ⟨v,hv,hv'⟩ := hex true j
  refine ⟨u,v,hu,hv,hu',hv',?_⟩
  have hz : ShellField.translateSequence (0 : Vec d) ω = ω :=
    funext fun n => ShellField.translate_zero (ω n)
  have hh := (he _ _ u v hu hv).2
  rw [hz, vecDot_basisVec_left] at hh
  simpa [matVecMul, basisVec_apply, M, weighted] using hh

theorem weighted_difference (hχ : isDirichletCellBump m B χ) (a s : ℝ)
    (w z u v : H1Function (cube (0 : Vec d) (m+2)))
    {g h : Vec d → Vec d}
    (hw : w.grad =ᵐ[volume.restrict (cube (0 : Vec d) (m+2))] g)
    (hz : z.grad =ᵐ[volume.restrict (cube (0 : Vec d) (m+2))] h) :
    weighted m a s χ g h - weighted m a s χ u.grad v.grad =
    weighted m a s χ (w-u).grad z.grad + weighted m a s χ u.grad (z-v).grad := by
  have hs : cube (0 : Vec d) m ⊆ cube (0 : Vec d) (m+2) :=
    Dirmean.dirichlet_openCube_mono 0 (by omega)
  have he : weighted m a s χ g h = weighted m a s χ w.grad z.grad := by
    unfold weighted volumeAverage
    congr 2
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hw,
      ae_restrict_of_ae_restrict_of_subset hs hz] with x hx hy
    simp only [hx,hy]
  rw [he]
  have hl := LocalBlock.localBlock_pairingLinear_apply hs χ hχ.1.continuous hχ.2.1 (a/s)
  unfold weighted
  simp only [← hl, map_sub, LinearMap.sub_apply]
  ring

end SpontaneousStochasticity.BlockExpansion.Matrix
