module

public import SpontaneousStochasticity.Depth.Sublevel
public import SpontaneousStochasticity.CutoffRegularity.Regularity
import SpontaneousStochasticity.CoarseObservables.CutoffAgreement
import SpontaneousStochasticity.Model.OmegaReg.BallBounds
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Comparison of the local depth with the common cutoff depth -/

public section

namespace SpontaneousStochasticity.Depth

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open CutoffRegularity Holdercut Algsuperdiff.Section4.Support Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open SpontaneousStochasticity.Classical
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem depth_innerCube_subset {j n : ℤ} {y x : Vec d}
    (hx : x ∈ openCube y (3 ^ (j - 1))) (hn : n ≤ j - 1) :
    openCube x (3 ^ n) ⊆ openCube y (3 ^ j) := by
  rw [openCube_eq_supBall _ (by positivity)] at hx
  rw [openCube_eq_supBall _ (by positivity), openCube_eq_supBall _ (by positivity)]
  intro z hz
  have hscale : (3 : ℝ) ^ n ≤ 3 ^ (j - 1) :=
    zpow_le_zpow_right₀ (by norm_num) hn
  have hthird : (3 : ℝ) ^ (j - 1) = 3 ^ j / 3 := by rw [zpow_sub₀ (by norm_num), zpow_one]
  have hpos : (0 : ℝ) < 3 ^ j := by positivity
  exact (dist_triangle z x y).trans_lt (by
    have hzx := Metric.mem_ball.mp hz
    have hxy := Metric.mem_ball.mp hx
    linarith only [hzx, hxy, hscale, hthird, hpos])

private theorem summable_localDepthShells (hγ : 0 < gamma) (ω : OmegaReg d gamma)
    (j m : ℤ) (y : Vec d) :
    Summable (fun l : ℕ => ⨆ x : openCube y (3 ^ j),
      matrixOperatorNorm (ω.1 (m - (l : ℤ)) x.1)) := by
  have hy : y ∈ openCube y (3 ^ j) := by
    rw [openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  let : Nonempty (openCube y (3 ^ j)) := ⟨⟨y, hy⟩⟩
  have hc : Continuous (vecNorm (d := d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.norm
  obtain ⟨A, hA, hbound⟩ := Model.omegaReg_value_deriv_bound ω.2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ x ∈ openCube y (3 ^ j), vecNorm x < (2 : ℝ) ^ k := by
    have hK := localDepth_isCompact_closure j y
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, fun x hx => ((le_abs_self _).trans (hB x (subset_closure hx))).trans_lt hk⟩
  let G (l : ℕ) := (1 + (k : ℝ) + m.natAbs + l) * (3 : ℝ) ^ (-gamma * (l : ℝ))
  have hG : Summable G := Viscous.anchoredStream_summable_shellWeight (neg_neg_of_pos hγ) _
  apply (hG.mul_left ((d : ℝ) ^ 2 * A * (3 : ℝ) ^ (gamma * (m : ℝ)))).of_nonneg_of_le
  · intro l
    exact Real.iSup_nonneg fun _ => matrixOperatorNorm_nonneg _
  · intro l
    apply ciSup_le
    intro x
    have hn : (m - (l : ℤ)).natAbs ≤ m.natAbs + l := by
      simpa only [sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_natCast] using
        Int.natAbs_add_le m (- (l : ℤ))
    have hnr : ((m - (l : ℤ)).natAbs : ℝ) ≤ (m.natAbs : ℝ) + l := by exact_mod_cast hn
    have hsqrt : Real.sqrt (1 + (k : ℝ) + (m - (l : ℤ)).natAbs) ≤
        1 + (k : ℝ) + m.natAbs + l := by
      have hnonneg : 0 ≤ (k : ℝ) + (m - (l : ℤ)).natAbs := by positivity
      refine (Real.sqrt_le_self_iff.2 (Or.inr (by linarith only [hnonneg]))).trans ?_
      linarith only [hnr]
    have hpow : (3 : ℝ) ^ (gamma * ((m - (l : ℤ) : ℤ) : ℝ)) =
        (3 : ℝ) ^ (gamma * (m : ℝ)) * (3 : ℝ) ^ (-gamma * (l : ℝ)) := by
      push_cast
      rw [show gamma * ((m : ℝ) - l) = gamma * (m : ℝ) + -gamma * (l : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    have hop (M : Mat d) : matrixOperatorNorm M ≤ (d : ℝ) ^ 2 * ‖M‖ := by
      refine (matrixOperatorNorm_le_matrixFrobeniusNorm M).trans
        ((matrixFrobeniusNorm_le_sum_abs_entries M).trans ?_)
      calc
        _ ≤ ∑ i : Fin d, ∑ k : Fin d, ‖M‖ := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun k _ => by
            simpa only [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm M
        _ = _ := by simp [pow_two, mul_assoc]
    calc
      _ ≤ (d : ℝ) ^ 2 * ‖ω.1 (m - (l : ℤ)) x.1‖ := hop _
      _ ≤ (d : ℝ) ^ 2 * (A * Real.sqrt (1 + (k : ℝ) + (m - (l : ℤ)).natAbs) *
          (3 : ℝ) ^ (gamma * ((m - (l : ℤ) : ℤ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbound k (m - (l : ℤ)) x.1 (hk x x.2)).1 (sq_nonneg _)
      _ = (d : ℝ) ^ 2 * A * Real.sqrt (1 + (k : ℝ) + (m - (l : ℤ)).natAbs) *
          (3 : ℝ) ^ (gamma * ((m - (l : ℤ) : ℤ) : ℝ)) := by ring
      _ ≤ (d : ℝ) ^ 2 * A * (1 + (k : ℝ) + m.natAbs + l) *
          (3 : ℝ) ^ (gamma * ((m - (l : ℤ) : ℤ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (sq_nonneg _) hA)) (by positivity)
      _ = _ := by rw [hpow]; dsimp only [G]; ring

/-- On the regularity carrier, any positive depth passing the global
interior estimates for the given cutoff bounds the least local depth. -/
private theorem localCutoffDepth_le_of_global_tests
    (hP : ShellLaw d gamma cstar P) (nu : {v : ℝ // 0 < v})
    {alpha Creg : ℝ} (hα : alpha ≤ 1) (hC : 0 ≤ Creg)
    (j m : ℤ) (y : Vec d) (hγ : 0 < gamma) (ω : OmegaReg d gamma)
    (N : ℕ) (hN : 0 < N)
    (hglobal :
      let Q := openCube y (3 ^ j)
      let V := openCube y (3 ^ (j - 1))
      let s := (effectiveDiffusivity P hP j nu : ℝ)
      ∀ sign : Bool, ∀ g : Vec d → Vec d, holdercutDataSeminorm Q g < ∞ →
        ∀ u : H1Function Q,
          IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) +
            (if sign then (1 : ℝ) else -1) •
              Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x) Q u g →
          (∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ Q)] u.toFun ∧
            ContinuousOn v V ∧ (V = closure Q → ∀ x ∈ closure Q \ Q, v x = 0) ∧
            ∀ x ∈ V, ∀ z ∈ V,
              (3 : ℝ) ^ (alpha * (j : ℝ)) * |v x - v z| ≤
                Creg * (3 : ℝ) ^ ((1 - alpha) * (N : ℝ) / 2) *
                  holdercutEstimateDatum j y s u.toFun g * euclideanDist x z ^ alpha) ∧
          ∀ x ∈ V ∩ Q, ∀ n : ℤ, n ≤ j - (N : ℤ) →
            let f := fun w => Real.sqrt (vecNormSq (u.grad w))
            Real.sqrt nu * normalizedL2On (truncatedOpenCube y x (3 ^ j) (3 ^ n)) f ≤
              Creg * (3 : ℝ) ^ ((1 - alpha) * ((j : ℝ) - n)) *
                (Real.sqrt nu * normalizedL2On Q f +
                  (Real.sqrt s)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2) *
                    (holdercutDataSeminorm Q g).toReal)) :
    localCutoffDepth hP nu alpha Creg j m y ω.1 ≤ (N : ℕ∞) := by
  classical
  let Q := openCube y (3 ^ j)
  let V := openCube y (3 ^ (j - 1))
  let s := (effectiveDiffusivity P hP j nu : ℝ)
  let : CompactSpace (closure Q) := isCompact_iff_compactSpace.1 (localDepth_isCompact_closure j y)
  apply (localCutoffDepth_le_coe_iff hP nu alpha Creg j m y ω.1 N hα hC).2
  refine ⟨summable_localDepthShells hγ ω j m y, hN, ?_⟩
  intro sign g hg u hu
  have hu' : IsDivFormWeakSolutionOn (fun x => (nu : ℝ) • (1 : Mat d) +
      (if sign then (1 : ℝ) else -1) • Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x)
      Q u g := by
    intro φ
    rw [← hu φ]
    apply setIntegral_congr_fun
    · rw [show Q = openCube y (3 ^ j) from rfl, openCube_eq_supBall _ (by positivity)]
      exact Metric.isOpen_ball.measurableSet
    · intro x hx
      dsimp only
      have hx' : x ∈ openCube y (3 ^ j) := hx
      have he : CoarseObservables.localCutoff (openCube y (3 ^ j)) m ω.1
          ⟨x, subset_closure hx'⟩ = Cutoff.cutoff m (Gauge.cutoffSampleOfOmegaReg hγ ω) x :=
        CoarseObservables.localCutoff_eq_abk_cutoff Q m
          (Gauge.cutoffSampleOfOmegaReg hγ ω) ⟨x, subset_closure hx⟩
      rw [dite_eq_left hx', he]
      cases sign <;> simp
  have hVQ : V ⊆ Q := by
    intro x hx
    exact depth_innerCube_subset hx (le_refl (j - 1)) (by
      rw [openCube_eq_supBall _ (by positivity)]
      exact Metric.mem_ball_self (by positivity))
  obtain ⟨⟨v, hvae, _, _, hholder⟩, henergy⟩ := hglobal sign g hg u hu'
  rw [inter_eq_left.mpr hVQ] at hvae henergy
  refine ⟨⟨v, hvae, fun x hx z hz => (hholder x hx z hz).trans ?_⟩, ?_⟩
  · have hdatum : 0 ≤ holdercutEstimateDatum j y s u.toFun g := by
      unfold holdercutEstimateDatum
      exact add_nonneg (normalizedL2On_nonneg _ _) (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr (effectiveDiffusivity P hP j nu).2.le)
          (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (div_le_self (mul_nonneg (sub_nonneg.mpr hα) (Nat.cast_nonneg N)) (by norm_num : (1 : ℝ) ≤ 2))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hC) hdatum) (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  · intro x hx n hn
    have he := henergy x hx n hn
    rwa [truncatedOpenCube, inter_eq_left.mpr (depth_innerCube_subset hx (by omega))] at he

/-- A comparison of depths on a common event transfers the global tail to the local depth. -/
theorem localCutoffDepth_tail_of_ae_le (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (alpha Creg : ℝ) (j m : ℤ) (y : Vec d)
    (X : ShellSequence d → ℕ)
    (hdom : ∀ᵐ ω ∂P.toMeasure, localCutoffDepth hP nu alpha Creg j m y ω ≤ (X ω : ℕ∞))
    (htail : ∀ k : ℕ, P.toMeasure {ω | k ≤ X ω} ≤
      ENNReal.ofReal (Creg * Real.exp
        (-((1 - alpha) ^ 2 * ((k : ℝ) - Creg)) / (Creg * gamma)))) (k : ℕ) :
    P.toMeasure {ω | (k : ℕ∞) ≤ localCutoffDepth hP nu alpha Creg j m y ω} ≤
      ENNReal.ofReal (Creg * Real.exp
        (-((1 - alpha) ^ 2 * ((k : ℝ) - Creg)) / (Creg * gamma))) := by
  refine (measure_mono_ae ?_).trans (htail k)
  filter_upwards [hdom] with ω hω hk
  exact Nat.cast_le.mp (hk.trans hω)

/-- The single common cutoff depth from Proposition 3.11 dominates every local depth on the fixed
cube simultaneously. Its tail applies at each cutoff. -/
theorem localCutoffDepth_domination_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcs : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg gamma0 : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧
      0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {gamma : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
        (hP : ShellLaw d gamma cstar P), gamma ≤ gamma0 →
        ∀ (j : ℤ) (y : Vec d) (nu : {v : ℝ // 0 < v}) (alpha : ℝ),
          0 < alpha → alpha ≤ 1 - Creg * Real.sqrt gamma →
          (∀ᵐ ω ∂P.toMeasure, ∀ m : ℤ, j ≤ m →
            localCutoffDepth hP nu alpha Creg j m y ω ≤
              (literalCutoffDepth hP nu C1 alpha kC j y ω : ℕ∞)) ∧
          ∀ m : ℤ, j ≤ m → ∀ k : ℕ,
            P.toMeasure {ω | (k : ℕ∞) ≤ localCutoffDepth hP nu alpha Creg j m y ω} ≤
              ENNReal.ofReal (Creg * Real.exp
                (-((1 - alpha) ^ 2 * ((k : ℝ) - Creg)) / (Creg * gamma))) := by
  obtain ⟨kC, C1, Creg, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, hreg⟩ :=
    cutoff_regularity d cstar hcs
  refine ⟨kC, C1, Creg, gamma0, hkC, hC1, hCreg, hg0, hg32, hcap, ?_⟩
  intro gamma P hP hγ j y nu alpha hα hαβ
  obtain ⟨_, _, _, _, htail, hreg⟩ := hreg hP hγ j y nu alpha hα hαβ
  have hα1 : alpha ≤ 1 := hαβ.trans (sub_le_self _ (mul_nonneg
    (zero_le_one.trans hCreg) (Real.sqrt_nonneg _)))
  have hpos := (CoarseObservables.cutoffABKModel P hP nu).shellPrefix.gamma_pos
  let X := literalCutoffDepth hP nu C1 alpha kC j y
  have hdom : ∀ᵐ ω ∂P.toMeasure, ∀ m : ℤ, j ≤ m →
      localCutoffDepth hP nu alpha Creg j m y ω ≤ (X ω : ℕ∞) := by
    filter_upwards [hreg] with ω hω
    obtain ⟨_, hω, htest⟩ := hω
    intro m hjm
    have hX : 0 < X ω := by
      classical
      unfold X literalCutoffDepth
      dsimp only
      split <;> omega
    refine localCutoffDepth_le_of_global_tests hP nu hα1 (zero_le_one.trans hCreg)
      j m y hpos ⟨ω, hω⟩ (X ω) hX ?_
    intro Q V s sign g hg u hu
    exact htest sign (some m) (fun l hl => by
      have he : l = m := Option.some.inj (Option.mem_def.mp hl).symm
      exact he ▸ hjm) g hg u hu V (Or.inl rfl)
  exact ⟨hdom, fun m hjm => localCutoffDepth_tail_of_ae_le hP nu alpha Creg j m y X
    (hdom.mono fun _ h => h m hjm) htail⟩

end SpontaneousStochasticity.Depth
