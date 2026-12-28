module

public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Deductions.Defect.Ellipticity
import SpontaneousStochasticity.Defect.EllipticityTail
import SpontaneousStochasticity.Defect.AnnealedIntegration
import SpontaneousStochasticity.Defect.GradientExpectation
import SpontaneousStochasticity.Defect.DepthChoice
import SpontaneousStochasticity.Defect.MeanIteration

/-! # Contraction and decay of the directional mean defect -/

public section

namespace SpontaneousStochasticity.Deductions.Defect

open Homogenization Homogenization.Book MeasureTheory Grad
open SpontaneousStochasticity.Defect
open Algsuperdiff.Section3.Provider.Besov
open CoarseObservables (relativeCoarseEllipticity)

/-- Step 2 of Proposition 4.8. The cutoff moment assumption and small initial mean response give
algebraic mean-defect decay. The smoothing and variance depths are both
chosen before the smallness threshold and the field. -/
theorem finiteCutoff_mean_response_decay {d : ℕ} [NeZero d] {A₀ ι : ℝ} (hA : 1 ≤ A₀) (hι : 1 ≤ ι) :
    ∃ c₀ α K : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧ 0 < α ∧ α ≤ 1 / 4 ∧ 0 < K ∧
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
      (_hJr : shellMeanDefect μ r ≤ c₀) →
      ∀ m : ℤ, r ≤ m → shellMeanDefect μ m ≤ K * (3 : ℝ) ^ (-α * ((m - r : ℤ) : ℝ)) := by
  obtain ⟨M, C, c, hM, hC, hc, B, hB, hcontrol⟩ :=
    Deductions.Defect.finiteCutoff_ellipticity_control (d := d) hA hι
  obtain ⟨C₂, hC₂, hStep₀⟩ := finiteCutoff_integrate_response_recursion (d := d) hM
  choose C₁ hC₁ hStep using hStep₀
  let Kd := ((Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1) ^ d
  have hKd : 0 ≤ Kd := by dsimp only [Kd]; positivity
  let A (kₛ : ℕ) := 3 * (C₁ kₛ * (1 + 4 * ((kₛ : ℝ) + 1)))
  have hA₁ (kₛ : ℕ) : 0 ≤ A kₛ := by
    exact mul_nonneg (by norm_num) (mul_nonneg (hC₁ kₛ) (by positivity))
  let C₁' (kₛ : ℕ) := A kₛ * (2 * Kd + 4)
  have hC₁' (kₛ : ℕ) : 0 ≤ C₁' kₛ := mul_nonneg (hA₁ kₛ) (by positivity)
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨kₛ, hkₛ, hs, kᵥ, hkᵥ, hv, c₀, hc₀, hc₀', hu⟩ :=
    finiteCutoff_choose_depths hd hM.le hC₂ C₁' hC₁'
  let k := kₛ + kᵥ
  have hk : 1 ≤ k := by dsimp only [k]; omega
  have hksk : kₛ ≤ k := Nat.le_add_right _ _
  let P₀ := (3 : ℝ) ^ (-(d : ℝ) * (kᵥ : ℝ))
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  have hP₀₁ : P₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  let R := (3 : ℝ) ^ ((k : ℝ) / 24)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let C₃ := C₁ kₛ * ((kₛ : ℝ) + 1) + 2 * (3 : ℝ) ^ d + A kₛ * (2 * R * M)
  have hC₃ : 0 ≤ C₃ := by
    dsimp only [C₃]
    exact add_nonneg (add_nonneg (mul_nonneg (hC₁ kₛ) (by positivity)) (by positivity))
      (mul_nonneg (hA₁ kₛ) (by positivity))
  let q := (C₃ + 1 / 2) / (C₃ + 1)
  have hq₀ : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq₁ : q < 1 := (div_lt_one (show 0 < C₃ + 1 by linarith)).mpr (by linarith)
  let c' := min (c / 2 * (3 : ℝ) ^ (-c * (k : ℝ))) c
  have hc' : 0 < c' := lt_min (by positivity) hc
  let C' := (A kₛ * Kd * (2 * B 4 ^ 2) + B 2) * Real.sqrt C
  have hB₂ := hB 2 (by norm_num)
  have hB₄ := hB 4 (by norm_num)
  have hC' : 0 ≤ C' := by
    dsimp only [C']
    exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hA₁ kₛ) hKd) (by positivity)) hB₂.le)
      (Real.sqrt_nonneg _)
  obtain ⟨α, K, hα, hα', hK, hiterate⟩ :=
    finiteCutoff_iterate_mean_recursion hq₀ hq₁ hc' hC' (Nat.zero_lt_of_lt hk)
  refine ⟨c₀, α, K, hc₀, hc₀', hα, hα', hK, ?_⟩
  intro γ cstar P hP κ r hκ ν μ s₀ hm hJr m hrm
  classical
  let u := Real.sqrt (s₀ : ℝ)
  let a := fun ω => skewRegCoeff ν (shellSkewContinuous hκ.2.1 ω)
  let ha := fun ω => skewRegCoeff_locallyUniformlyElliptic ν ν.2
    (shellSkewContinuous hκ.2.1 ω) (hκ.2.2.1 ω)
  let i : Fin d := ⟨0, hd⟩
  let e : Vec d := Pi.single i 1
  have he : vecNormSq e = 1 := by simp [e, vecNormSq, vecDot, Pi.single_apply]
  let Z := fun T ω => relativeCoarseEllipticity T (finiteRangeCoeffFamily hκ ν ω) (1 / 48) s₀
  let ζ := fun T ω => u • coarseScaleSeparation (a ω) (ha ω) T (u⁻¹ • e) (u • e)
  let J := shellMeanDefect μ
  have hJ₀ : ∀ m, 0 ≤ J m := (shell_meanDefect_nonnegative_antitone hP hκ ν.1 ν.2).1
  have hJmono : Antitone J := (shell_meanDefect_nonnegative_antitone hP hκ ν.1 ν.2).2
  let Jn := fun n : ℕ => J (r + (n : ℤ))
  have hStep' (n : ℕ) (hn : k + 1 ≤ n) :
      Jn n ≤ q * Jn (n - k) + C' * Real.exp (-c' * (3 : ℝ) ^ (c' * (n : ℝ))) := by
    let l := r + (n : ℤ)
    let Q := originCube d l
    let Qprev := originCube d (l - 1)
    let X := J (l - (k : ℤ)) - J l
    let ε := C * Real.exp (-c * (3 : ℝ) ^ (c * ((n - k : ℕ) : ℝ)))
    have hε : 0 ≤ ε := by dsimp only [ε]; positivity
    let S := toMeasurable P.toMeasure {ω | M < Z Q ω}
    let G := Sᶜ
    have hGmeas : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
    have hG (ω : ShellSequence d) (hω : ω ∈ G) : Z Q ω ≤ M := by
      exact le_of_not_gt (fun h => hω (subset_toMeasurable P.toMeasure {ω | M < Z Q ω} h))
    have hTile (T : TriadicCube d) (hT : l - (k : ℤ) ≤ T.scale) :
        P.toMeasure.real {ω | M < Z T ω} ≤ ε ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm (Z T) (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal (B p) := by
      let g := (T.scale - r).toNat
      have hgap : T.scale - (g : ℤ) = r := by dsimp only [g, l] at *; omega
      have hgn : n - k ≤ g := by dsimp only [g, l] at *; omega
      obtain ⟨hP', hM'⟩ := hcontrol hP hκ ν s₀ hm T g hgap
      refine ⟨hP'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le), hM'⟩
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left (by exact_mod_cast hgn) hc.le)
    have hprob : P.toMeasure.real Gᶜ ≤ ε := by
      change P.toMeasure.real (Sᶜ)ᶜ ≤ _
      rw [compl_compl, Measure.real, measure_toMeasurable]
      exact (hTile Q (by change l - (k : ℤ) ≤ l; omega)).1
    have hZ₂ : eLpNorm (Z Qprev) 2 P.toMeasure ≤ ENNReal.ofReal (B 2) := by
      have H := (hTile Qprev (by change l - (k : ℤ) ≤ l - 1; omega)).2 2 (by norm_num)
      simpa only [ENNReal.ofReal_ofNat] using H
    let H := 3 * (2 * (R * M) * X +
      Kd * P₀ * (2 * M * J (l - (k : ℤ)) + 2 * B 4 ^ 2 * Real.sqrt ε) +
      4 * c₀ * J (l - (k : ℤ)))
    have hGrad (j : ℕ) (hj : j ≤ kₛ) (W : TriadicCube d) (hW : W ∈ descendantsAtDepth Q j) :
        MemLp (ζ W) 2 P.toMeasure ∧ (∫ ω in G, vecNormSq (ζ W ω) ∂P.toMeasure) ≤ H := by
      have hw : W.scale = l - (j : ℤ) := scale_eq_sub_of_mem_descendantsAtDepth hW
      have hdepth : j + kᵥ ≤ k := Nat.add_le_add_right hj _
      have hlow : l - (k : ℤ) ≤ W.scale - (kᵥ : ℤ) := by rw [hw]; dsimp only [k]; omega
      have hrt : r ≤ W.scale - (kᵥ : ℤ) := by dsimp only [l] at hlow; omega
      have hZ₄ (T : TriadicCube d) (hT : l - (k : ℤ) ≤ T.scale) :
          eLpNorm (Z T) 4 P.toMeasure ≤ ENNReal.ofReal (B 4) := by
        simpa only [ENNReal.ofReal_ofNat] using (hTile T hT).2 4 (by norm_num)
      have hT (T : TriadicCube d) (hT : T ∈ descendantsAtDepth W kᵥ) :
          l - (k : ℤ) ≤ T.scale := (scale_eq_sub_of_mem_descendantsAtDepth hT).symm ▸ hlow
      have hWl : l - (k : ℤ) ≤ W.scale := hlow.trans (sub_le_self _ (Int.natCast_nonneg kᵥ))
      have hWlp := (finiteCutoff_sample_gradient_moment hP hκ ν W e he hM.le hB₄.le hε
        (hZ₄ W hWl) (hTile W hWl).1).1
      refine ⟨hWlp, ?_⟩
      have hh := finiteCutoff_integral_gradient_on_good hP hκ ν Q W j kᵥ hW hrt e he G hGmeas
        hM.le hB₄.le hε hG (fun T hmem => hZ₄ T (hT T hmem))
        (fun T hmem => (hTile T (hT T hmem)).1) hWlp hJr
      refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num))
      · have hJdiff : J (W.scale - (kᵥ : ℤ)) - J W.scale ≤ X :=
          sub_le_sub (hJmono hlow) (hJmono (by rw [hw]; omega))
        have hD₀ : 0 ≤ J (W.scale - (kᵥ : ℤ)) - J W.scale :=
          sub_nonneg.mpr (hJmono (sub_le_self _ (Int.natCast_nonneg kᵥ)))
        have hpow : (3 : ℝ) ^ (((j + kᵥ : ℕ) : ℝ) / 24) ≤ R :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (div_le_div_of_nonneg_right (by exact_mod_cast hdepth) (by norm_num))
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hM.le)
          (by norm_num)) hJdiff hD₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hJmono hlow) (by positivity : 0 ≤ 2 * M)) (le_refl _))
          (mul_nonneg hKd hP₀)
      · exact mul_le_mul_of_nonneg_left (hJmono hlow) (by positivity : 0 ≤ 4 * c₀)
    have hraw := hStep kₛ hP hκ ν l hksk hk e he G hGmeas hB₂.le hε hG hprob hZ₂ hGrad
    have hprev : J l ≤ J (l - 1) := hJmono (by omega)
    have hW₀ := hJ₀ (l - (k : ℤ))
    have hsmall : C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (kₛ : ℝ)) +
        A kₛ * ((2 * Kd * P₀ * M) + 4 * c₀) ≤ 1 / 2 := by
      have hv' : A kₛ * (2 * Kd * P₀ * M) ≤ 1 / 6 := by
        refine le_trans ?_ hv
        dsimp only [C₁']
        have hmul := mul_nonneg (hA₁ kₛ) (mul_nonneg hP₀ hM.le)
        nlinarith only [hmul]
      have hu' : A kₛ * (4 * c₀) ≤ 1 / 6 := by
        refine le_trans ?_ hu
        dsimp only [C₁']
        nlinarith only [mul_nonneg (mul_nonneg (hA₁ kₛ) hKd) hc₀.le]
      linarith only [hs, hv', hu']
    let E := (A kₛ * Kd * (2 * B 4 ^ 2) + B 2) * Real.sqrt ε
    have hraw' : J (l - 1) ≤ C₃ * X + (1 / 2) * J (l - (k : ℤ)) + E := by
      have hJm := mul_le_mul_of_nonneg_left (hJmono (show l - (k : ℤ) ≤ l by omega))
        (show 0 ≤ C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (kₛ : ℝ)) by positivity)
      have hβ := mul_le_mul_of_nonneg_right hsmall hW₀
      have hrest := mul_le_mul_of_nonneg_right hP₀₁
        (show 0 ≤ A kₛ * Kd * (2 * B 4 ^ 2) * Real.sqrt ε by
          exact mul_nonneg (mul_nonneg (mul_nonneg (hA₁ kₛ) hKd) (by positivity)) (Real.sqrt_nonneg _))
      change J (l - 1) ≤ C₁ kₛ * (H + ((kₛ : ℝ) + 1) * (X + 4 * H)) +
        C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (kₛ : ℝ)) * J l + (2 * (3 : ℝ) ^ d) * X + B 2 * Real.sqrt ε at hraw
      dsimp only [C₃, H, E, A] at hraw hrest hβ ⊢
      linarith only [hraw, hJm, hβ, hrest]
    have hAbs := finiteCutoff_absorb_defect_difference hC₃ hprev hraw'
    have hE : E / (C₃ + 1) ≤ C' * Real.exp (-c' * (3 : ℝ) ^ (c' * (n : ℝ))) := by
      have hC₃' : 0 < C₃ + 1 := by linarith
      have hE₀ : 0 ≤ E := by
        dsimp only [E]
        exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hA₁ kₛ) hKd) (by positivity)) hB₂.le) (Real.sqrt_nonneg _)
      refine (div_le_self hE₀ (by linarith)).trans ?_
      dsimp only [E, ε, C']
      rw [Real.sqrt_mul hC.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC'
      apply Real.exp_le_exp.mpr
      have hshift : (3 : ℝ) ^ (c * ((n - k : ℕ) : ℝ)) =
          (3 : ℝ) ^ (-c * (k : ℝ)) * (3 : ℝ) ^ (c * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), Nat.cast_sub (show k ≤ n by omega)]
        congr 1
        ring
      rw [hshift]
      have hcoef : c' ≤ c / 2 * (3 : ℝ) ^ (-c * (k : ℝ)) := min_le_left _ _
      have hexp : (3 : ℝ) ^ (c' * (n : ℝ)) ≤ (3 : ℝ) ^ (c * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
      have hmul := mul_le_mul hcoef hexp (by positivity) (show 0 ≤ c / 2 * _ by positivity)
      nlinarith only [hmul]
    have hcast : l - (k : ℤ) = r + ((n - k : ℕ) : ℤ) := by
      rw [Nat.cast_sub (show k ≤ n by omega)]
      dsimp only [l]
      omega
    exact (hAbs.2.2.trans (add_le_add (le_refl _) hE)).trans_eq (by rw [hcast])
  let n := (m - r).toNat
  have hn : r + (n : ℤ) = m := by dsimp only [n]; omega
  have hn' : (n : ℝ) = ((m - r : ℤ) : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr hrm))
  have hjn : Antitone Jn := fun _ _ h => hJmono (by omega)
  have hJstart : Jn 0 ≤ 1 := by
    change J (r + (0 : ℤ)) ≤ _
    rw [add_zero]
    exact hJr.trans (hc₀'.trans (by norm_num))
  have hh := hiterate Jn hjn hJstart hStep' n
  change J (r + (n : ℤ)) ≤ _ at hh
  rwa [hn, hn'] at hh

end SpontaneousStochasticity.Deductions.Defect
