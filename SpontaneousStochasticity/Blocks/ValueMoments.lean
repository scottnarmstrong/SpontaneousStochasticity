module

public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.Blocks.Fields
import SpontaneousStochasticity.Blocks.MomentTools
import SpontaneousStochasticity.Blocks.ShellScale
import SpontaneousStochasticity.CoarseObservables.Model
import SpontaneousStochasticity.Gridholder.ABK
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section3.Provider.Stream.LargeCubeLinfty
import Algsuperdiff.Section3.Provider.Orlicz.TsumTriangle
import Algsuperdiff.Section3.Provider.Corrector.ShellSumCarrierLaw

/-! # The value moment of the normalized finite block

The ABK translated increment bound combines centered independent values
and oscillations. Cover an enlarged observation cube by a uniformly
bounded number of cubes at the lower end of the band.
-/

public section

namespace SpontaneousStochasticity.Blocks

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open Homogenization Homogenization.Book.Ch02 Homogenization.IndependentSums MeasureTheory
open scoped Matrix.Norms.Elementwise

private theorem centered_sub_mem_originCube {d : ℕ} {ell r : ℤ}
    (h : ell ≤ r) {z x : Vec d} (hx : x ∈ openCube z ((3 : ℝ) ^ ell)) :
    x - z ∈ openCubeSet (originCube d r) := by
  rw [← cubeSetAt_zero_eq_openCubeSet, Gridholder.gridholder_cubeSetAt_eq_openCube]
  intro i _
  have hx' := hx i (Set.mem_univ _)
  have he := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h
  change z i - _ < x i ∧ x i < z i + _ at hx'
  change 0 - (3 : ℝ) ^ r / 2 < x i - z i ∧ x i - z i < 0 + (3 : ℝ) ^ r / 2
  constructor <;> linarith only [hx'.1, hx'.2, he]

private theorem openCube_center_mem {d : ℕ} (z : Vec d) (ell : ℤ) :
    z ∈ openCube z ((3 : ℝ) ^ ell) := by
  intro i _
  change z i - (3 : ℝ) ^ ell / 2 < z i ∧ z i < z i + (3 : ℝ) ^ ell / 2
  exact ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩

private noncomputable def valueCoverFactor (d : ℕ) : ℝ :=
  Real.sqrt (largeCubeLogConst * (max (d : ℝ) 1) * 3) * streamLinftyConst (max d 1)

private theorem valueCoverFactor_pos (d : ℕ) : 0 < valueCoverFactor d := by
  unfold valueCoverFactor
  have hd : (1 : ℝ) ≤ max (d : ℝ) 1 := le_max_right _ _
  exact mul_pos (Real.sqrt_pos.2 (by have := largeCubeLogConst_pos; positivity))
    (streamLinftyConst_pos (zero_lt_one.trans_le (le_max_right _ _)))

private theorem finite_increment_sup_tail {d : ℕ} (M : ABKModel d) {n b ell : ℤ}
    (hnb : n < b) (hell : ell ≤ n + 3) (z : Vec d) :
    IsBigOWith M.P.toMeasure (gammaSigma 2)
      (fun j => skewSupNorm (openCube z ((3 : ℝ) ^ ell)) (Cutoff.finiteShellIncrement j n b))
      (valueCoverFactor d * Real.sqrt ((b : ℝ) - (n : ℝ)) * (3 : ℝ) ^ (M.gamma * (b : ℝ))) := by
  let s := subcubeShifts d n (n + 3)
  have hs : s.Nonempty := subcubeShifts_nonempty _ _ _
  let Y (q : Fin d → ℤ) := translatedIncrementSupBound (z + subcubeCenter n q) n b
  let A := streamLinftyConst d *
    min (Real.sqrt M.gamma⁻¹) (Real.sqrt ((b : ℝ) - (n : ℝ))) * (3 : ℝ) ^ (M.gamma * (b : ℝ))
  have hd1 : 1 ≤ d := (by norm_num : 1 ≤ 2).trans M.shellPrefix.dimension
  have hD : 0 < streamLinftyConst d := streamLinftyConst_pos (zero_lt_one.trans_le hd1)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hD.le
    (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
  have htail := Provider.Orlicz.isBigOWith_gammaSigma_finset_sup'_of_nonempty s hs
    (σ := 2) (by norm_num) hA
    (fun q _ => isBigOWith_gammaSigma_translatedIncrementSupBound M hnb (z + subcubeCenter n q))
  have hle (j : ShellSequence d) :
      skewSupNorm (openCube z ((3 : ℝ) ^ ell)) (Cutoff.finiteShellIncrement j n b) ≤
        s.sup' hs (fun q => Y q j) := by
    let Q := openCube z ((3 : ℝ) ^ ell)
    have : Nonempty Q := ⟨⟨z, openCube_center_mem z ell⟩⟩
    apply ciSup_le
    intro x
    obtain ⟨q, hq, hx⟩ := exists_subcubeShift_mem n (n + 3)
      (centered_sub_mem_originCube hell x.2)
    rw [mem_translateSet_iff_sub_mem] at hx
    have hx' : x.1 ∈ translateSet (z + subcubeCenter n q) (openCubeSet (originCube d n)) := by
      rw [mem_translateSet_iff_sub_mem, ← sub_sub]
      exact hx
    exact (matrixOperatorNorm_finiteShellIncrement_le_translatedIncrementSupBound _ j _ _ hx').trans
      (Finset.le_sup' (fun q => Y q j) hq)
  refine (htail.of_le hle).mono_scale ?_
  have hlog := three_mul_max_one_log_card_subcubeShifts_le d hd1 (show n < n + 3 by omega)
  have hlog' : 3 * max 1 (Real.log (s.card : ℝ)) ≤ largeCubeLogConst * (d : ℝ) * 3 := by
    simpa only [s, Int.cast_add, Int.cast_ofNat, add_sub_cancel_left] using hlog
  have hroot :
      (3 * max 1 (Real.log (s.card : ℝ))) ^ (2 : ℝ)⁻¹ ≤
        Real.sqrt (largeCubeLogConst * (d : ℝ) * 3) := by
    rw [Real.sqrt_eq_rpow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    apply Real.rpow_le_rpow (by positivity) hlog'
    positivity
  unfold valueCoverFactor
  rw [max_eq_left hd1, max_eq_left (show 1 ≤ (d : ℝ) by exact_mod_cast hd1)]
  calc
    _ ≤ Real.sqrt (largeCubeLogConst * (d : ℝ) * 3) *
        (streamLinftyConst d * Real.sqrt ((b : ℝ) - (n : ℝ)) * (3 : ℝ) ^ (M.gamma * (b : ℝ))) :=
      (mul_le_mul_of_nonneg_right hroot hA).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le)
            (by positivity)) (Real.sqrt_nonneg _))
    _ = _ := by ring

private theorem skewSupNorm_scale_le {d : ℕ} (ell : ℤ) (z : Vec d) {c : ℝ} (hc : 0 ≤ c)
    {f : Vec d → Mat d} (hf : Continuous f) :
    skewSupNorm (openCube z ((3 : ℝ) ^ ell)) (fun x => c • f x) ≤
      c * skewSupNorm (openCube z ((3 : ℝ) ^ ell)) f := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  have : Nonempty Q := ⟨⟨z, openCube_center_mem z ell⟩⟩
  have hK : IsCompact (closure Q) := by
    dsimp [Q]
    rw [Classical.closure_openCube_eq_supClosedBall z (by positivity)]
    exact isCompact_closedBall _ _
  have hB : BddAbove (Set.range fun x : Q => matrixOperatorNorm (f x.1)) := by
    refine (hK.image (ShellField.continuous_matrixOperatorNorm.comp hf)).bddAbove.mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, subset_closure x.2, rfl⟩
  apply ciSup_le
  intro x
  rw [matrixOperatorNorm_smul_real, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (le_ciSup hB x) hc

/-- Supremum on a bounded cube is measurable for measurable evaluations of
continuous realizations. -/
theorem skewSupNorm_measurable_of_continuous {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ell : ℤ) (z : Vec d) {F : Ω → Vec d → Mat d} (hF : ∀ j, Continuous (F j))
    (hFm : ∀ x, Measurable (fun j => F j x)) :
    Measurable (fun j => skewSupNorm (openCube z ((3 : ℝ) ^ ell)) (F j)) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  have : Nonempty Q := ⟨⟨z, openCube_center_mem z ell⟩⟩
  have hK : IsCompact (closure Q) := by
    dsimp [Q]
    rw [Classical.closure_openCube_eq_supClosedBall z (by positivity)]
    exact isCompact_closedBall _ _
  refine measurable_ciSup_of_continuous (fun j => ShellField.continuous_matrixOperatorNorm.comp
    ((hF j).comp continuous_subtype_val)) (fun j => ?_)
    (fun x => ShellField.continuous_matrixOperatorNorm.measurable.comp (hFm x.1))
  refine (hK.image (ShellField.continuous_matrixOperatorNorm.comp (hF j))).bddAbove.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, subset_closure x.2, rfl⟩

/-- A finite shell increment has continuous sample realizations. -/
theorem continuous_finite_increment {d : ℕ} (j : ShellSequence d) (n b : ℤ) :
    Continuous (Cutoff.finiteShellIncrement j n b) := by
  have heq : (Cutoff.finiteShellIncrement j n b : Vec d → Mat d) =
      Provider.Corrector.shellSumValuePath n b j :=
    funext fun x => (Provider.Corrector.shellSumValuePath_apply n b j x).symm
  rw [heq]
  exact (Provider.Corrector.shellSumValuePath n b j).continuous

/-- Each spatial evaluation of a finite increment is measurable. -/
theorem measurable_finite_increment_eval {d : ℕ} (n b : ℤ) (x : Vec d) :
    Measurable (fun j : ShellSequence d => Cutoff.finiteShellIncrement j n b x) := by
  let : MeasurableAdd₂ (Mat d) := inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  simp_rw [finiteShellIncrement_eq_sum]
  exact Finset.measurable_sum _ fun k _ => (ShellField.measurable_eval x).comp (measurable_pi_apply k)

private theorem normalized_value_amplitude_le {gamma cstar sigma D : ℝ}
    (hg : 0 < gamma) (hc : 0 < cstar) (hD : 0 ≤ D) {m a b : ℤ}
    (hb : (b : ℝ) ≤ gamma⁻¹)
    (hs : sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + b : ℤ) : ℝ)) ≤
      2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * (b : ℝ))) :
    sigma⁻¹ * (D * Real.sqrt (((m+b : ℤ) : ℝ) - ((m+a : ℤ) : ℝ)) *
      (3 : ℝ) ^ (gamma * ((m+b : ℤ) : ℝ))) ≤
        (6 * D / Real.sqrt cstar) * Real.sqrt (gamma * ((b : ℝ) - (a : ℝ))) := by
  have he := mul_le_mul_of_nonneg_left hb hg.le
  rw [mul_inv_cancel₀ hg.ne'] at he
  have hpow : (3 : ℝ) ^ (gamma * (b : ℝ)) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he
  have hs' := hs.trans (mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ 2 * Real.sqrt (gamma / cstar)))
  rw [Int.cast_add, Int.cast_add, add_sub_add_left_eq_sub]
  calc
    _ = D * Real.sqrt ((b : ℝ) - (a : ℝ)) *
        (sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m+b : ℤ) : ℝ))) := by push_cast; ring
    _ ≤ D * Real.sqrt ((b : ℝ) - (a : ℝ)) * (2 * Real.sqrt (gamma / cstar) * 3) :=
      mul_le_mul_of_nonneg_left hs' (mul_nonneg hD (Real.sqrt_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul hg.le, Real.sqrt_div hg.le]
      ring

private theorem normalized_increment_sup_moment {d : ℕ} {gamma cstar sigma : ℝ}
    (hg : 0 < gamma) (hc : 0 < cstar) (hσ : 0 < sigma)
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m a b ell : ℤ) (hab : a < b) (hb : (b : ℝ) ≤ gamma⁻¹)
    (hell : ell ≤ m + a + 3) (z : Vec d) (p : ℝ) (hp : 1 ≤ p)
    (hs : sigma⁻¹ * (3 : ℝ) ^ (gamma * ((m + b : ℤ) : ℝ)) ≤
      2 * Real.sqrt (gamma / cstar) * (3 : ℝ) ^ (gamma * (b : ℝ))) :
    eLpNorm (fun j => skewSupNorm (openCube z ((3 : ℝ) ^ ell)) (fun x =>
      sigma⁻¹ • Cutoff.finiteShellIncrement j (m + a) (m + b) x))
      (ENNReal.ofReal p) P.toMeasure ≤
        ENNReal.ofReal (gammaMomentConst 2 * (6 * valueCoverFactor d / Real.sqrt cstar) *
          Real.sqrt (p * gamma * ((b : ℝ) - (a : ℝ)))) := by
  let Q := openCube z ((3 : ℝ) ^ ell)
  let F (j : ShellSequence d) := Cutoff.finiteShellIncrement j (m + a) (m + b)
  let X (j : ShellSequence d) := skewSupNorm Q (fun x => sigma⁻¹ • F j x)
  let A := (6 * valueCoverFactor d / Real.sqrt cstar) * Real.sqrt (gamma * ((b : ℝ) - (a : ℝ)))
  have hσ0 := inv_nonneg.mpr hσ.le
  have htail := finite_increment_sup_tail (CoarseObservables.cutoffABKModel P hP nu)
    (n := m + a) (b := m + b) (ell := ell) (by omega) hell z
  have hscale := normalized_value_amplitude_le (m := m) (a := a) hg hc (valueCoverFactor_pos d).le hb hs
  have hX : IsBigOWith P.toMeasure (gammaSigma 2) X A :=
    ((IsBigOWith.const_mul hσ0 htail).mono_scale hscale).of_le
      (fun j => skewSupNorm_scale_le ell z hσ0 (continuous_finite_increment j (m + a) (m + b)))
  have hXm : Measurable X :=
    skewSupNorm_measurable_of_continuous ell z
      (fun j => (continuous_const_smul sigma⁻¹ : Continuous (fun A : Mat d => sigma⁻¹ • A)).comp
        (continuous_finite_increment j (m + a) (m + b)))
      (fun x => (continuous_const_smul sigma⁻¹ : Continuous (fun A : Mat d => sigma⁻¹ • A)).measurable.comp
        (measurable_finite_increment_eval (m + a) (m + b) x))
  have hX0 (j : ShellSequence d) : 0 ≤ X j :=
    Real.iSup_nonneg fun _ => matrixOperatorNorm_nonneg _
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have ha : 0 < A := by dsimp [A]; have := valueCoverFactor_pos d; positivity
  have hm := eLpNorm_le_of_gammaTwo hXm hX0 ha hp hX
  refine hm.trans_eq (congrArg ENNReal.ofReal ?_)
  dsimp only [A]
  rw [mul_assoc p, Real.sqrt_mul (zero_lt_one.trans_le hp).le]
  ring

/-- The second line of the block moment estimate, on translated cubes
of scale at most `m+3`. -/
theorem normalized_upperBlock_value_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m a b ell : ℤ),
          0 ≤ a → a < b → (b : ℝ) ≤ gamma⁻¹ → ell ≤ m + 3 →
          ∀ (z : Vec d) (p : ℝ), 1 ≤ p →
            eLpNorm (fun j => skewSupNorm (openCube z ((3 : ℝ) ^ ell))
              (normalizedUpperBlock P hP nu m b a j))
              (ENNReal.ofReal p) P.toMeasure ≤
                ENNReal.ofReal (C * Real.sqrt (p * gamma * ((b : ℝ) - (a : ℝ)))) := by
  obtain ⟨g0, hg0, hg032, hscale⟩ := normalized_shell_scale d cstar hcstar
  refine ⟨g0, gammaMomentConst 2 * (6 * valueCoverFactor d / Real.sqrt cstar), hg0, hg032,
    mul_pos (gammaMomentConst_pos (by norm_num))
      (div_pos (mul_pos (by norm_num) (valueCoverFactor_pos d)) (Real.sqrt_pos.2 hcstar)), ?_⟩
  intro gamma hgamma hsmall P hP nu m a b ell ha hab hb hell z p hp
  apply normalized_increment_sup_moment hgamma hcstar (effectiveDiffusivity P hP m nu).2
    P hP nu m a b ell hab hb (by omega) z p hp
  simpa only [add_sub_cancel_left] using hscale gamma hgamma hsmall P hP nu (m + b) m

end SpontaneousStochasticity.Blocks
