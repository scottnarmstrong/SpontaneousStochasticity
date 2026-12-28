module

public import SpontaneousStochasticity.Deductions.Nondeg.Action
public import SpontaneousStochasticity.Riesz.RegularizedSymbol
import SpontaneousStochasticity.TranslationSpectral.Convolution
import SpontaneousStochasticity.TranslationSpectral.Reality
import SpontaneousStochasticity.Riesz.MultiplierLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Transport of a stationary symbol along an intertwining map

Schwartz regularizations express the Borel calculus by averages of shifts.
Testing in Fourier space and passing to the limit identifies the symbol.
-/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open MeasureTheory Homogenization TranslationSpectral Riesz EuclideanProjection Filter
  Algsuperdiff.Probability.Stationary
open scoped ENNReal Topology ComplexInnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [AddAction (Vec d) Ω] [MeasurableConstVAdd (Vec d) Ω] [VAddInvariantMeasure (Vec d) Ω μ]
variable [ContinuousOrbits d μ]

open BoundedContinuousFunction

theorem entry_limit (i j : Fin d) (f : Lp ℂ 2 μ) :
    Tendsto (fun n : ℕ => ∫ x, regularizedRieszKernel n i j x • U x f)
      atTop (𝓝 (entry i j f)) := by
  have he (n : ℕ) : (∫ x, regularizedRieszKernel n i j x • U x f) =
      unitaryBoundedMultiplier U Uzero Uadd Ucont _
        (measurable_regularizedRieszSymbol n i j) (norm_regularizedRieszSymbol_le n i j) f := by
    obtain ⟨hm, hc⟩ := unitarySpectralApply_convolution U Uzero Uadd Ucont f
      (regularizedRieszKernel n i j) (regularizedRieszKernel n i j).integrable
    simp_rw [integral_regularizedRieszKernel_character] at hm hc
    rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ f hm]
    exact hc.symm
  simp_rw [he]
  exact tendsto_unitaryBoundedMultiplier_of_bounded_ae U Uzero Uadd Ucont
    (fun n => regularizedRieszSymbol n i j) (fun n => measurable_regularizedRieszSymbol n i j) _
    (measurable_complexGradientSymbol_entry i j) (fun n => norm_regularizedRieszSymbol_le n i j)
    (norm_complexGradientSymbol_entry_le i j) f (ae_of_all _ (tendsto_regularizedRieszSymbol i j))

theorem integrable_orbit {φ : Freq d → ℂ} (hφ : Integrable φ) (f : Lp ℂ 2 μ) :
    Integrable fun x => φ x • U x f :=
  hφ.smul_bdd ‖f‖ (Ucont f).aestronglyMeasurable
    (ae_of_all _ fun _ => (LinearIsometryEquiv.norm_map _ _).le)

/-- Reflection symmetry ensures that taking real coordinates loses no information. -/
theorem entry_real (i j : Fin d) (f : Lp ℝ 2 μ) :
    let g := entry i j (Complex.ofRealCLM.compLpL 2 μ f)
    Complex.ofRealCLM.compLpL 2 μ (Complex.reCLM.compLpL 2 μ g) = g := by
  let v := Complex.ofRealCLM.compLpL 2 μ f
  have hv : shellLpConjugation μ v = v := by
    apply Lp.ext
    filter_upwards [ae_shellLpConjugation μ v, Complex.ofRealCLM.coeFn_compLpL f] with ω h₁ h₂
    exact h₁.trans (by simp [v, h₂])
  have hc (x : Freq d) (w : Lp ℂ 2 μ) :
      shellLpConjugation μ (U x w) = U x (shellLpConjugation μ w) := by
    let hx := measurePreserving_const_vadd (μ := μ) x.ofLp
    apply Lp.ext
    filter_upwards [ae_shellLpConjugation μ (U x w), Lp.coeFn_compMeasurePreserving w hx,
      Lp.coeFn_compMeasurePreserving (shellLpConjugation μ w) hx,
      hx.quasiMeasurePreserving.ae_eq_comp (ae_shellLpConjugation μ w)] with ω h₁ h₂ h₃ h₄
    exact h₁.trans ((congrArg (starRingEnd ℂ) h₂).trans (h₃.trans h₄).symm)
  have he : shellLpConjugation μ (entry i j v) = entry i j v := by
    unfold entry
    rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ v
      (MemLp.of_bound (measurable_complexGradientSymbol_entry i j).aestronglyMeasurable 1
        (ae_of_all _ (norm_complexGradientSymbol_entry_le i j)))]
    apply unitarySpectralApply_real U Uzero Uadd Ucont _ hc (inner_shellLpConjugation μ) v hv
    intro ξ
    rw [Complex.conj_ofReal]
    congr 1
    simpa only [neg_smul, one_smul] using congrArg (fun M => M i j)
      (euclideanGradientSymbol_smul (-1) (by norm_num) ξ)
  let g := entry i j v
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (Complex.reCLM.compLpL 2 μ g),
    Complex.reCLM.coeFn_compLpL g, ae_shellLpConjugation μ g] with ω h₁ h₂ h₃
  have h : g ω = conj (g ω) := by simpa only [g, he] using h₃
  exact h₁.trans ((congrArg Complex.ofRealCLM h₂).trans
    (Complex.conj_eq_iff_re.mp h.symm))

private theorem integrate_phase (φ : Freq d → ℂ) (hφ : Integrable φ)
    (G : Freq d → Lp ℂ 2 (volume : Measure (Freq d))) (hG : Integrable G)
    (w : Lp ℂ 2 (volume : Measure (Freq d))) (c : ℝ)
    (he : ∀ x, G x =ᵐ[volume] fun ξ => φ x * innerProbChar x (c • ξ) * w ξ)
    (m : Freq d → ℂ) (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ 1)
    (hi : ∀ ξ, (∫ x, φ x * innerProbChar x ξ) = m ξ) :
    (⇑(∫ x, G x)) =ᵐ[volume] fun ξ => m (c • ξ) * w ξ := by
  let b (ξ : Freq d) := m (c • ξ) * w ξ
  have hb' : MemLp b 2 volume := (Lp.memLp w).mono
    (((hm.comp ((measurable_const (a := c)).smul measurable_id)).mul (Lp.stronglyMeasurable w).measurable).aestronglyMeasurable)
    (ae_of_all _ fun ξ => by
      simpa only [b, norm_mul, one_mul] using mul_le_mul_of_nonneg_right (hb (c • ξ)) (norm_nonneg (w ξ)))
  suffices (∫ x, G x) = hb'.toLp b by rw [this]; exact hb'.coeFn_toLp
  apply ext_inner_left ℂ
  intro u
  let k (ξ : Freq d) := inner ℂ (u ξ) (w ξ)
  have hk : Integrable k := L2.integrable_inner u w
  have hp : Integrable (fun p : Freq d × Freq d => φ p.1 * k p.2 * innerProbChar p.1 (c • p.2)) := by
    refine (hφ.mul_prod hk).mono ?_ (ae_of_all _ fun p => ?_)
    · have hch : Continuous (fun p : Freq d × Freq d => (innerProbChar p.1 (c • p.2) : ℂ)) := by
        simp only [innerProbChar_apply]
        fun_prop
      exact (hφ.mul_prod hk).aestronglyMeasurable.mul hch.aestronglyMeasurable
    · simp [innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]
  rw [← integral_inner hG, L2.inner_def u (hb'.toLp b)]
  calc
    _ = ∫ x, ∫ ξ, φ x * k ξ * innerProbChar x (c • ξ) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [he x] with ξ h
      rw [h]
      change inner ℂ (u ξ) ((φ x * innerProbChar x (c • ξ)) • w ξ) = _
      rw [inner_smul_right, mul_right_comm]
    _ = ∫ ξ, ∫ x, φ x * k ξ * innerProbChar x (c • ξ) := integral_integral_swap hp
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hb'.coeFn_toLp] with ξ h
      rw [h]
      change _ = inner ℂ (u ξ) (m (c • ξ) • w ξ)
      rw [inner_smul_right, ← hi, ← integral_mul_const]
      simp_rw [mul_right_comm (φ _) (k ξ)]
      rfl

/-- Frequency transport for a map sending each shift to a character.
Any nonzero change of frequency scale leaves the degree-zero symbol fixed. -/
theorem transport (i j : Fin d) (f : Lp ℂ 2 μ)
    (T : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 (volume : Measure (Freq d)))
    (c : ℝ) (hc : c ≠ 0)
    (h : ∀ (x : Freq d) (z : ℂ), T (z • U x f) =ᵐ[volume]
      fun ξ => z * innerProbChar x (c • ξ) * T f ξ) :
    T (entry i j f) =ᵐ[volume] fun ξ => (euclideanGradientSymbol ξ i j : ℂ) * T f ξ := by
  let G (n : ℕ) := ∫ x, regularizedRieszKernel n i j x • U x f
  have ht : Tendsto (fun n => T (G n)) atTop (𝓝 (T (entry i j f))) :=
    (T.continuous.tendsto _).comp (entry_limit i j f)
  have he (n : ℕ) : T (G n) =ᵐ[volume] fun ξ => regularizedRieszSymbol n i j (c • ξ) * T f ξ := by
    have hg := integrable_orbit (regularizedRieszKernel n i j).integrable f
    unfold G
    rw [← T.integral_comp_comm hg]
    exact integrate_phase _ (regularizedRieszKernel n i j).integrable _
      (T.integrable_comp hg) (T f) c (fun x => h x _) _
      (measurable_regularizedRieszSymbol n i j) (norm_regularizedRieszSymbol_le n i j)
      (integral_regularizedRieszKernel_character n i j)
  obtain ⟨σ, hσ, ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  filter_upwards [ha, ae_all_iff.2 he] with ξ h₁ h₂
  refine tendsto_nhds_unique h₁ ?_
  have hl := ((tendsto_regularizedRieszSymbol i j (c • ξ)).comp hσ.tendsto_atTop).mul_const (T f ξ)
  rw [euclideanGradientSymbol_smul c hc] at hl
  exact hl.congr (fun n => (h₂ (σ n)).symm)

end

end SpontaneousStochasticity.Deductions.Nondeg
