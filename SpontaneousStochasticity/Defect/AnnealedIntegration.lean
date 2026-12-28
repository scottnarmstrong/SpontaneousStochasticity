module

public import SpontaneousStochasticity.Defect.GradientMoments
public import SpontaneousStochasticity.Defect.ResponseDefectMean
import SpontaneousStochasticity.Defect.Recursion
import SpontaneousStochasticity.Defect.GradientGood
import SpontaneousStochasticity.Defect.EllipticityTail
import SpontaneousStochasticity.Defect.AverageIntegrals
import SpontaneousStochasticity.Defect.ExceptionalIntegral
import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrating the deterministic fixed-cutoff recursion -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization Homogenization.Book MeasureTheory Grad
open Homogenization.Book.Ch05.Section53
open Algsuperdiff.Section3.Provider.Besov
open CoarseObservables (relativeCoarseEllipticity)

private theorem finiteCutoff_child_sum_eq_partition {d : ℕ} [NeZero d]
    (a : RegCoeffField d) (ha : Ch04.AELocallyUniformlyEllipticField a) (Q : TriadicCube d)
    (p q : Vec d) :
    let J := fun R => Ch04.restrictionResponseJObservableCubeSet R p q a
    (∑ R ∈ descendantsAtDepth Q 1, 2 * (J R - J Q)) =
      (2 * (3 : ℝ) ^ d) * JUpperBoundWeakNorms.responseJPartitionDefectOnFamilyAtDepth
        (Ch04.triadicCoeffFamilyOfAELocallyUniformlyEllipticField a ha) Q 1 p q := by
  intro J
  rw [← WeakNormsMaximizer.descendantsAverage_restrictionResponseJObservableCubeSet_sub_eq_responseJPartitionDefectOnDependentFamily]
  let T := descendantsAtDepth Q 1
  let N := (T.card : ℝ)
  have hN : 0 < N := by
    dsimp only [N, T]
    exact_mod_cast (descendantsAtDepth_nonempty Q 1).card_pos
  have heN : N = (3 : ℝ) ^ d := by
    dsimp only [N, T]
    rw [descendantsAtDepth_card, pow_one, Nat.cast_pow, Nat.cast_ofNat]
  change (∑ R ∈ T, 2 * (J R - J Q)) = _
  rw [← heN, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change 2 * ((∑ R ∈ T, J R) - N * J Q) = 2 * N * (N⁻¹ * (∑ R ∈ T, J R) - J Q)
  field_simp [hN.ne']

/-- The good-event gradient bound can be inserted in the expectation of the
exact deterministic recursion. The preceding-scale response on the bad event
uses its own second moment and the parent bad-event probability. -/
theorem finiteCutoff_integrate_response_recursion {d : ℕ} [NeZero d] {M : ℝ} (hM : 0 < M) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ kₛ : ℕ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
      (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v})
      (m : ℤ) {k : ℕ} (_hks : kₛ ≤ k) (_hk : 1 ≤ k)
      (e : Vec d) (_he : vecNormSq e = 1) (G : Set (ShellSequence d)) (_hGmeas : MeasurableSet G)
      {B₂ ε H : ℝ} (_hB₂ : 0 ≤ B₂) (_hε : 0 ≤ ε),
      let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
      let ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
        (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
      let μ := shellSkewCoeffLaw P ν hκ
      let s₀ : {v : ℝ // 0 < v} := ⟨shellEffectiveConductivity μ,
        (shell_effectiveConductivity_limit hP hκ ν.1 ν.2).1⟩
      let s := Real.sqrt (s₀ : ℝ)
      let Q := originCube d m
      let Qprev := originCube d (m - 1)
      let Z := fun T ω => relativeCoarseEllipticity T (finiteRangeCoeffFamily hκ ν ω) (1 / 48) s₀
      let ζ := fun T ω => s • coarseScaleSeparation (a ω) (ha ω) T (s⁻¹ • e) (s • e)
      (∀ ω ∈ G, Z Q ω ≤ M) →
      P.toMeasure.real Gᶜ ≤ ε →
      eLpNorm (Z Qprev) 2 P.toMeasure ≤ ENNReal.ofReal B₂ →
      (∀ j ≤ kₛ, ∀ R ∈ descendantsAtDepth Q j, MemLp (ζ R) 2 P.toMeasure ∧
        (∫ ω in G, vecNormSq (ζ R ω) ∂P.toMeasure) ≤ H) →
      let X := shellMeanDefect μ (m - (k : ℤ)) - shellMeanDefect μ m
      shellMeanDefect μ (m - 1) ≤
        C₁ * (H + ((kₛ : ℝ) + 1) * (X + 4 * H)) +
        C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (kₛ : ℝ)) * shellMeanDefect μ m +
        (2 * (3 : ℝ) ^ d) * X + B₂ * Real.sqrt ε := by
  obtain ⟨C₂, hC₂, hrec⟩ := finiteCutoff_response_recursion (d := d) hM
  refine ⟨C₂, hC₂, fun kₛ => ?_⟩
  obtain ⟨C₁, hC₁, hrec₁⟩ := hrec kₛ
  refine ⟨C₁, hC₁, ?_⟩
  intro γ cstar P hP κ ρ hκ ν m k hks hk e he G hGmeas B₂ ε H hB₂ hε a ha μ s₀ s Q Qprev Z ζ
    hG hprob hZ₂ hGrad X
  let p := s⁻¹ • e
  let q := s • e
  let J := fun R ω => Ch04.restrictionResponseJObservableCubeSet R p q (a ω)
  let T := Finset.Icc (m - (kₛ : ℤ)) m
  let j := fun n : ℤ => (m - n).toNat
  let D := fun n ω => WeakNormsMaximizer.responseDefectAverageAtScale m n p q (a ω)
  let V := fun n ω => descendantsAverage Q (j n) (fun R => vecNormSq (ζ Q ω - ζ R ω))
  let Y := fun ω => vecNormSq (ζ Q ω)
  let F := fun ω => JUpperBoundWeakNorms.responseJPartitionDefectOnFamilyAtDepth
    (finiteRangeCoeffFamily hκ ν ω) Q 1 p q
  let b := C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (kₛ : ℝ))
  let c := 2 * (3 : ℝ) ^ d
  let RHS := fun ω => C₁ * (Y ω + ∑ n ∈ T, (D n ω + V n ω)) + b * J Q ω + c * F ω
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hJ (R : TriadicCube d) := finiteCutoff_integral_sample_response hP hκ ν R e he
  have hmono := (shell_meanDefect_nonnegative_antitone hP hκ ν.1 ν.2).2
  have hY := hGrad 0 (Nat.zero_le _) Q (by simp)
  have hYi : Integrable Y P.toMeasure := finiteCutoff_integrable_vecNormSq hY.1
  have hpoint (ω : ShellSequence d) (hω : ω ∈ G) : J Qprev ω ≤ RHS ω := by
    have hh := hrec₁ (a ω) (ha ω) m s₀ p q (hG ω hω)
    exact hh.trans_eq (by
      change _ = C₁ * (Y ω + ∑ n ∈ T, (D n ω + V n ω)) + b * J Q ω + c * F ω
      rw [finiteCutoff_child_sum_eq_partition (a ω) (ha ω) Q p q]
      rfl)
  have hj (n : ℤ) (hn : n ∈ T) : j n ≤ kₛ := by
    have hh := (Finset.mem_Icc.mp hn).1
    dsimp only [j]
    omega
  have hDm (n : ℤ) (hn : n ∈ T) : Integrable (D n) P.toMeasure ∧
      (∫ ω in G, D n ω ∂P.toMeasure) ≤ X := by
    have hd := finiteCutoff_integral_response_partition_defect hP hκ ν Q (j n) e he
    have hEq : D n = fun ω => JUpperBoundWeakNorms.responseJPartitionDefectOnFamilyAtDepth
        (finiteRangeCoeffFamily hκ ν ω) Q (j n) p q := by
      funext ω
      exact WeakNormsMaximizer.responseDefectAverageAtScale_eq_responseJPartitionDefectOnDependentFamily
        (a ω) (ha ω) m n p q
    rw [hEq]
    refine ⟨hd.2.1, (setIntegral_le_integral hd.2.1 (Filter.Eventually.of_forall hd.1)).trans ?_⟩
    rw [hd.2.2]
    have hn' := (Finset.mem_Icc.mp hn).2
    have hs : Q.scale - (j n : ℤ) = n := by
      change m - ((m - n).toNat : ℤ) = n
      omega
    rw [hs]
    apply sub_le_sub_right
    apply hmono
    have hlow := (Finset.mem_Icc.mp hn).1
    omega
  have hVm (n : ℤ) (hn : n ∈ T) : Integrable (V n) P.toMeasure ∧
      (∫ ω in G, V n ω ∂P.toMeasure) ≤ 4 * H := by
    let W := fun R ω => vecNormSq (ζ Q ω - ζ R ω)
    have hWi (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q (j n)) :
        Integrable (W R) P.toMeasure :=
      finiteCutoff_integrable_vecNormSq (hY.1.sub (hGrad (j n) (hj n hn) R hR).1)
    have hi := finiteCutoff_integral_descendantsAverage (μ := P.toMeasure.restrict G) Q (j n) W
      (fun R hR => (hWi R hR).integrableOn)
    refine ⟨(finiteCutoff_integral_descendantsAverage Q (j n) W hWi).1, ?_⟩
    change (∫ ω in G, descendantsAverage Q (j n) (fun R => W R ω) ∂P.toMeasure) ≤ _
    rw [hi.2]
    calc
      _ ≤ descendantsAverage Q (j n) (fun _ => 4 * H) := by
        apply descendantsAverage_le_descendantsAverage
        intro R hR
        have hRi := (hGrad (j n) (hj n hn) R hR)
        have hnorm := integral_mono (μ := P.toMeasure.restrict G) (hWi R hR).integrableOn
          ((hYi.add (finiteCutoff_integrable_vecNormSq hRi.1)).const_mul 2).integrableOn
          (fun ω => finiteCutoff_vecNormSq_sub (ζ Q ω) (ζ R ω))
        change _ ≤ ∫ ω in G, 2 * (Y ω + vecNormSq (ζ R ω)) ∂P.toMeasure at hnorm
        rw [integral_const_mul, integral_add hYi.integrableOn
          (finiteCutoff_integrable_vecNormSq hRi.1).integrableOn] at hnorm
        have hnorm' : (∫ ω in G, W R ω ∂P.toMeasure) ≤
          2 * ((∫ ω in G, vecNormSq (ζ Q ω) ∂P.toMeasure) +
            ∫ ω in G, vecNormSq (ζ R ω) ∂P.toMeasure) := hnorm
        linarith only [hnorm', hY.2, hRi.2]
      _ = _ := descendantsAverage_const_eq Q (j n) _
  have hJQi : Integrable (J Q) P.toMeasure := (hJ Q).1
  have hJprev : Integrable (J Qprev) P.toMeasure := (hJ Qprev).1
  have hJint : (∫ ω in G, J Q ω ∂P.toMeasure) ≤ shellMeanDefect μ m :=
    (setIntegral_le_integral hJQi (Filter.Eventually.of_forall (fun ω =>
      Ch04.restrictionResponseJObservableCubeSet_nonneg Q p q (a ω)))).trans_eq (hJ Q).2
  have hF := finiteCutoff_integral_response_partition_defect hP hκ ν Q 1 e he
  have hFi : Integrable F P.toMeasure := hF.2.1
  have hFint : (∫ ω in G, F ω ∂P.toMeasure) ≤ X := by
    refine (setIntegral_le_integral hFi (Filter.Eventually.of_forall hF.1)).trans (hF.2.2.trans_le ?_)
    apply sub_le_sub_right
    apply hmono
    change m - (k : ℤ) ≤ m - 1
    omega
  have hDV (n : ℤ) (hn : n ∈ T) : Integrable (fun ω => D n ω + V n ω) P.toMeasure :=
    (hDm n hn).1.add (hVm n hn).1
  have hDVsum : Integrable (fun ω => ∑ n ∈ T, (D n ω + V n ω)) P.toMeasure :=
    integrable_finsetSum _ hDV
  have hRHS : Integrable RHS P.toMeasure :=
    (((hYi.add hDVsum).const_mul C₁).add (hJQi.const_mul b)).add (hFi.const_mul c)
  have hmain := integral_mono_ae hJprev.integrableOn hRHS.integrableOn
    ((ae_restrict_iff' hGmeas).2 (Filter.Eventually.of_forall hpoint))
  have hsum : (∫ ω in G, ∑ n ∈ T, (D n ω + V n ω) ∂P.toMeasure) ≤ ((kₛ : ℝ) + 1) * (X + 4 * H) := by
    rw [integral_finsetSum _ (fun n hn => (hDV n hn).integrableOn)]
    refine (Finset.sum_le_sum (g := fun _ => X + 4 * H) (fun n hn => ?_)).trans_eq ?_
    · rw [integral_add (hDm n hn).1.integrableOn (hVm n hn).1.integrableOn]
      exact add_le_add (hDm n hn).2 (hVm n hn).2
    · rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc, show
        (m + 1 - (m - (kₛ : ℤ))).toNat = kₛ + 1 by omega, Nat.cast_add, Nat.cast_one]
  have hmain' : (∫ ω in G, J Qprev ω ∂P.toMeasure) ≤
      C₁ * (H + ((kₛ : ℝ) + 1) * (X + 4 * H)) + b * shellMeanDefect μ m + c * X := by
    change _ ≤ ∫ ω in G, C₁ * (Y ω + ∑ n ∈ T, (D n ω + V n ω)) + b * J Q ω + c * F ω ∂P.toMeasure at hmain
    have hi₁ : IntegrableOn (fun ω => C₁ * (Y ω + ∑ n ∈ T, (D n ω + V n ω)))
        G P.toMeasure := ((hYi.add hDVsum).const_mul C₁).integrableOn
    have hi₂ : IntegrableOn (fun ω => b * J Q ω) G P.toMeasure := (hJQi.const_mul b).integrableOn
    have hi₃ : IntegrableOn (fun ω => c * F ω) G P.toMeasure := (hFi.const_mul c).integrableOn
    have hi₁₂ : IntegrableOn (fun ω => C₁ * (Y ω + ∑ n ∈ T, (D n ω + V n ω)) + b * J Q ω)
        G P.toMeasure := hi₁.add hi₂
    rw [integral_add hi₁₂ hi₃, integral_add hi₁ hi₂,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add hYi.integrableOn hDVsum.integrableOn] at hmain
    exact hmain.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hY.2 hsum) hC₁)
      (mul_le_mul_of_nonneg_left hJint hb)) (mul_le_mul_of_nonneg_left hFint hc))
  have hnJ (ω : ShellSequence d) : 0 ≤ J Qprev ω :=
    Ch04.restrictionResponseJObservableCubeSet_nonneg Qprev p q (a ω)
  have hLJ : eLpNorm (J Qprev) 2 P.toMeasure ≤ ENNReal.ofReal B₂ := by
    refine (eLpNorm_mono_real hJprev.aestronglyMeasurable (fun ω => ?_)).trans hZ₂
    rw [Real.norm_of_nonneg (hnJ ω)]
    exact (finiteCutoff_sample_response_le_ellipticity (a ω) (ha ω) Qprev s₀ e he).2
  have hbad := (finiteCutoff_integral_exceptional_le hnJ hGmeas.compl hB₂ hLJ hε hprob).2
  rw [integral_indicator hGmeas.compl] at hbad
  have hJP : (∫ ω, J Qprev ω ∂P.toMeasure) = shellMeanDefect μ (m - 1) := (hJ Qprev).2
  rw [← hJP, ← integral_add_compl hGmeas hJprev]
  exact add_le_add hmain' hbad

end SpontaneousStochasticity.Defect
