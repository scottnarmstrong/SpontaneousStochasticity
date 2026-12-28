module

public import SpontaneousStochasticity.Energyform.WeakOperators
public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
import SpontaneousStochasticity.Energyform.WeakCompactness
import SpontaneousStochasticity.Energyform.Uniqueness
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-! # Weak limits of the zero-extended killed resolvents -/

public section

namespace SpontaneousStochasticity.Energyform

open DivergenceFormProcess.Form Homogenization Interfaces.Energyform MeasureTheory Resolvent Filter Set TopologicalSpace
open scoped Distributions ENNReal RealInnerProductSpace Topology

variable {d : ℕ}

/-- The restriction of a whole-space (L^2) load to an open set. -/
noncomputable def energyform_restrictLoad (f : ScalarL2 (Set.univ : Set (Vec d)))
    (Q : Set (Vec d)) : ScalarL2 Q :=
  ((Lp.memLp f).mono_measure (Measure.restrict_mono (subset_univ Q) le_rfl)).toLp f

theorem energyform_restrictLoad_ae (f : ScalarL2 (Set.univ : Set (Vec d))) (Q : Set (Vec d)) :
    ⇑(energyform_restrictLoad f Q) =ᵐ[volume.restrict Q] ⇑f :=
  MemLp.coeFn_toLp _

private theorem restrictLoad_norm_le (f : ScalarL2 (Set.univ : Set (Vec d))) (Q : Set (Vec d)) :
    ‖energyform_restrictLoad f Q‖ ≤ ‖f‖ := by
  rw [energyform_restrictLoad, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ Q) le_rfl))

/-- The extension of a cube Dirichlet function as a whole-space Sobolev test. -/
noncomputable def energyform_zeroExtend {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    (u : H10Function Q) : H1Function (Set.univ : Set (Vec d)) :=
  (u.extendByZeroToOpenSuperset hQ isOpen_univ (subset_univ Q)).toH1Function

theorem energyform_zeroExtend_apply {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    (u : H10Function Q) :
    (⇑(energyform_zeroExtend hQ u)) = Q.indicator (⇑u.toH1Function) := by
  rw [energyform_zeroExtend, H10Function.extendByZeroToOpenSuperset_toFun]
  rfl

private theorem zeroExtend_grad {Q : Set (Vec d)} (hQ : MeasurableSet Q) (u : H10Function Q) :
    (energyform_zeroExtend hQ u).grad = Q.indicator u.toH1Function.grad := by
  rw [energyform_zeroExtend, H10Function.extendByZeroToOpenSuperset_grad]
  rfl

private theorem zeroExtend_norms {Q : Set (Vec d)} (hQ : MeasurableSet Q) (u : H10Function Q) :
    ‖(energyform_zeroExtend hQ u).toScalarL2‖ = ‖u.toH1Function.toScalarL2‖ ∧
      ‖(energyform_zeroExtend hQ u).gradToHilbertVectorL2‖ =
        ‖u.toH1Function.gradToHilbertVectorL2‖ := by
  constructor
  · simp only [H1Function.toScalarL2, toScalarL2, Lp.norm_toLp, volumeMeasureOn,
      Measure.restrict_univ, energyform_zeroExtend_apply, eLpNorm_indicator_eq_eLpNorm_restrict hQ]
  · simp only [H1Function.gradToHilbertVectorL2, toHilbertVectorL2OfVecField, toHilbertVectorL2,
      Lp.norm_toLp, volumeMeasureOn, Measure.restrict_univ, zeroExtend_grad]
    have h : hilbertifyVecField (Q.indicator u.toH1Function.grad) =
        Q.indicator (hilbertifyVecField u.toH1Function.grad) := by
      funext x
      by_cases hx : x ∈ Q
      · simp only [hilbertifyVecField, indicator_of_mem hx]
      · simp only [hilbertifyVecField, indicator_of_notMem hx]
        rfl
    rw [h, eLpNorm_indicator_eq_eLpNorm_restrict hQ]

/-- Every compact set lies in all sufficiently large cubes of the
triadic exhaustion. -/
theorem eventually_subset_energyform_triadicCube {K : Set (Vec d)} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, K ⊆ (triadicCube d ⟨n + 1, Nat.succ_pos n⟩ : Set (Vec d)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec d)
  have ht : Tendsto (fun n : ℕ => (3 : ℝ) ^ (n + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).comp
      ((show StrictMono (fun n : ℕ => n + 1) from fun _ _ h => Nat.succ_lt_succ h).tendsto_atTop)
  filter_upwards [ht.eventually_ge_atTop (2 * R)] with n hn
  change K ⊆ openCube 0 ((3 : ℝ) ^ (n + 1))
  rw [Classical.openCube_eq_supBall 0 (by positivity)]
  exact hR.trans (Metric.ball_subset_ball (by linarith only [hn]))

variable {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (nu : {v : ℝ // 0 < v}) (lam : ℝ)

private theorem testCLM_h1 (φ : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (u : H1Function (Set.univ : Set (Vec d))) :
    energyform_testCLM hg j nu lam φ (u.toScalarL2, u.gradToHilbertVectorL2) =
      lam * (∫ x, u x * φ x) +
        (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (u.grad x))
          (fun i => fderiv ℝ (⇑φ) x (basisVec i))) := by
  rw [energyform_testCLM_apply]
  have hscalar : ⇑u.toScalarL2 =ᵐ[volume] ⇑u := by
    simpa only [volumeMeasureOn, Measure.restrict_univ] using u.coeFn_toScalarL2
  have hvec : ⇑u.gradToHilbertVectorL2 =ᵐ[volume] hilbertifyVecField u.grad := by
    simpa only [volumeMeasureOn, Measure.restrict_univ] using u.coeFn_gradToHilbertVectorL2
  rw [integral_congr_ae (hscalar.mono fun x hx => congrArg (· * φ x) hx)]
  congr 1
  apply integral_congr_ae
  filter_upwards [wholeGradientIso_ae u.gradToHilbertVectorL2, hvec] with x hx hx'
  rw [hx, hx']
  rfl

private theorem killed_zeroExtend_test {Q : Set (Vec d)} (hQ : IsOpen Q)
    (f : ScalarL2 (Set.univ : Set (Vec d))) (u : H10Function Q)
    (hu : DivergenceFormProcess.Form.IsScalarForcedWeakSolution
      (fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x) Q
      (fun x => energyform_restrictLoad f Q x - lam * u.toH1Function x) u.toH1Function)
    (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) (hφ : tsupport (⇑φ) ⊆ Q) :
    let w := energyform_zeroExtend hQ.measurableSet u
    energyform_testCLM hg j nu lam φ (w.toScalarL2, w.gradToHilbertVectorL2) =
      inner ℝ f (energyform_testL2 φ) := by
  let v := H10Function.ofContDiff hQ φ.contDiff φ.hasCompactSupport hφ
  have hv := hu.2 v
  have hfφ : IntegrableOn (fun x => energyform_restrictLoad f Q x * φ x) Q :=
    (Lp.memLp (energyform_restrictLoad f Q)).integrable_mul v.toH1Function.memL2
  have huφ : IntegrableOn (fun x => lam * (u.toH1Function x * φ x)) Q :=
    (u.toH1Function.memL2.integrable_mul v.toH1Function.memL2).const_mul lam
  change (∫ x in Q, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x)
      (u.toH1Function.grad x)) (fun i => fderiv ℝ (⇑φ) x (basisVec i))) =
      ∫ x in Q, (energyform_restrictLoad f Q x - lam * u.toH1Function x) * φ x at hv
  simp only [sub_mul, mul_assoc] at hv
  rw [integral_sub hfφ huφ, integral_const_mul] at hv
  dsimp only
  rw [testCLM_h1, energyform_testL2_pairing]
  have h₁ : ∫ x, (energyform_zeroExtend hQ.measurableSet u) x * φ x =
      ∫ x in Q, u.toH1Function x * φ x := by
    rw [← integral_indicator hQ.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (indicator_mul_left Q _ _ (i := x)).symm
  have h₂ : (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x)
        ((energyform_zeroExtend hQ.measurableSet u).grad x))
        (fun i => fderiv ℝ (⇑φ) x (basisVec i))) =
      ∫ x in Q, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x)
        (u.toH1Function.grad x)) (fun i => fderiv ℝ (⇑φ) x (basisVec i)) := by
    rw [zeroExtend_grad, ← integral_indicator hQ.measurableSet]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    by_cases hx : x ∈ Q
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, matVecMul_zero, vecDot_zero_left]
  have h₃ : (∫ x in Q, energyform_restrictLoad f Q x * φ x) = ∫ x, f x * φ x := by
    have h := integral_congr_ae ((energyform_restrictLoad_ae f Q).mono fun x hx =>
      congrArg (· * φ x) hx)
    refine h.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
    have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hφ hx'))
    rw [hz, mul_zero]
  rw [h₁, h₂, ← h₃]
  linarith only [hv]

/-- The zero-extended killed resolvents converge weakly in H¹. Every compact
test eventually fits inside the cube, so all weak subsequential limits solve
the whole-space equation and coincide by uniqueness. -/
theorem dissResolvent_exhaustion_weak [NeZero d] (hd : 2 ≤ d) (hlam : 0 < lam)
    (f : ScalarL2 (Set.univ : Set (Vec d))) :
    ∃ (u : ∀ n : ℕ, H10Function (triadicCube d ⟨n + 1, Nat.succ_pos n⟩ : Set (Vec d)))
      (v : H1Function (Set.univ : Set (Vec d))),
      (∀ n : ℕ, ZeroTraceSobolev.ofH10Function (u n) =
        killedResolvent hg j 0 ((3 : ℝ) ^ (n + 1)) nu.property hlam.le
          (energyform_restrictLoad f (triadicCube d ⟨n + 1, Nat.succ_pos n⟩))) ∧
      (∀ L : (ScalarL2 (Set.univ : Set (Vec d)) ×
          HilbertVectorL2 (Set.univ : Set (Vec d))) →L[ℝ] ℝ,
        let w (n : ℕ) := energyform_zeroExtend
          (triadicCube d ⟨n + 1, Nat.succ_pos n⟩).isOpen.measurableSet (u n)
        Tendsto (fun n => L ((w n).toScalarL2, (w n).gradToHilbertVectorL2))
          atTop (𝓝 (L (v.toScalarL2, v.gradToHilbertVectorL2)))) ∧
      isWholeSpaceWeakResolvent hg j nu lam f
        (v.toScalarL2, wholeGradientIso v.gradToHilbertVectorL2) := by
  classical
  let Q (n : ℕ) := triadicCube d ⟨n + 1, Nat.succ_pos n⟩
  let F (n : ℕ) := energyform_restrictLoad f (Q n)
  have hsolve (n : ℕ) := killedResolvent_exists_weak_lift hg j 0 ((3 : ℝ) ^ (n + 1))
    nu.property hlam.le (F n)
  choose u hclass hweak using hsolve
  let w (n : ℕ) := energyform_zeroExtend (Q n).isOpen.measurableSet (u n)
  have hbounds (n : ℕ) := killedWeak_l2_bounds nu.property hlam
    (Eventually.of_forall (Viscous.anchoredStream_skew hg j)) (F n) (u n) (hweak n)
  have h₁ (n : ℕ) : ‖(w n).toScalarL2‖ ≤ lam⁻¹ * ‖f‖ := by
    rw [(zeroExtend_norms (Q n).isOpen.measurableSet (u n)).1]
    exact (hbounds n).1.trans (mul_le_mul_of_nonneg_left (restrictLoad_norm_le f (Q n))
      (inv_nonneg.mpr hlam.le))
  have h₂ (n : ℕ) : ‖(w n).gradToHilbertVectorL2‖ ≤
      Real.sqrt (nu.1⁻¹ * (4 * lam)⁻¹) * ‖f‖ := by
    rw [(zeroExtend_norms (Q n).isOpen.measurableSet (u n)).2]
    have hsq : ‖(u n).toH1Function.gradToHilbertVectorL2‖ ^ 2 ≤
        (nu.1⁻¹ * (4 * lam)⁻¹) * ‖F n‖ ^ 2 := by
      rw [mul_assoc, le_inv_mul_iff₀ nu.property]
      exact (hbounds n).2
    have hc : 0 ≤ nu.1⁻¹ * (4 * lam)⁻¹ := by
      exact mul_nonneg (inv_nonneg.mpr nu.property.le) (inv_nonneg.mpr (by positivity))
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (restrictLoad_norm_le f (Q n)) (Real.sqrt_nonneg _))
  have hlimit (v : H1Function (Set.univ : Set (Vec d))) (ρ : ℕ → ℕ)
      (hρ : Tendsto ρ atTop atTop)
      (ht : ∀ L : (ScalarL2 (Set.univ : Set (Vec d)) ×
          HilbertVectorL2 (Set.univ : Set (Vec d))) →L[ℝ] ℝ,
        Tendsto (fun n => L ((w (ρ n)).toScalarL2, (w (ρ n)).gradToHilbertVectorL2))
          atTop (𝓝 (L (v.toScalarL2, v.gradToHilbertVectorL2)))) :
      isWholeSpaceWeakResolvent hg j nu lam f
        (v.toScalarL2, wholeGradientIso v.gradToHilbertVectorL2) := by
    apply (wholeWeakResolvent_iff_tests hg j nu lam f (v.toScalarL2, v.gradToHilbertVectorL2)).2
    refine ⟨h1_pair_mem_h1GraphClosedSubmodule v, fun φ => ?_⟩
    have he := hρ.eventually (eventually_subset_energyform_triadicCube φ.hasCompactSupport)
    have heq : ∀ᶠ n in atTop,
        energyform_testCLM hg j nu lam φ ((w (ρ n)).toScalarL2, (w (ρ n)).gradToHilbertVectorL2) =
          inner ℝ f (energyform_testL2 φ) :=
      he.mono fun n hn => killed_zeroExtend_test hg j nu lam (Q (ρ n)).isOpen f (u (ρ n))
        (hweak (ρ n)) φ hn
    exact tendsto_nhds_unique (ht (energyform_testCLM hg j nu lam φ))
      (tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm))
  obtain ⟨v, σ, hσ, ht⟩ := exists_energyform_h1_weakSubsequence w _ _ h₁ h₂
  have hv := hlimit v σ hσ.tendsto_atTop ht
  refine ⟨u, v, hclass, fun L => ?_, hv⟩
  apply tendsto_of_subseq_tendsto
  intro ρ hρ
  obtain ⟨z, τ, hτ, hz⟩ := exists_energyform_h1_weakSubsequence (w ∘ ρ) _ _
    (fun n => h₁ (ρ n)) (fun n => h₂ (ρ n))
  have hz' := hlimit z (ρ ∘ τ) (hρ.comp hτ.tendsto_atTop) hz
  have he := dissResolvent_unique hd hlam hz' hv
  have he₁ : z.toScalarL2 = v.toScalarL2 := congrArg Prod.fst he
  have he₂ : z.gradToHilbertVectorL2 = v.gradToHilbertVectorL2 :=
    wholeGradientIso.injective (congrArg Prod.snd he)
  exact ⟨τ, by simpa only [Function.comp_def, he₁, he₂] using hz L⟩

end SpontaneousStochasticity.Energyform
