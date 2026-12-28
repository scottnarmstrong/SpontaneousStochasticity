module

public import SpontaneousStochasticity.Invariance.KilledPairing
public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Classical.Laplace
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Reversal of the viscous killed semigroups -/

public section

namespace SpontaneousStochasticity.Invariance

open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.Semigroup
open MeasureTheory Resolvent Set Viscous ZeroTraceSobolev
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

variable {d : ℕ}

private theorem diss_laplace_zero {F : ℝ → ℝ} (hF : Continuous F)
    (hB : ∃ B, ∀ t, |F t| ≤ B)
    (hz : ∀ lam : PositiveShift, ∫ t in Ici (0 : ℝ), Real.exp (-(lam : ℝ) * t) * F t = 0)
    {t : ℝ} (ht : 0 ≤ t) : F t = 0 := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hI : e ⁻¹' Ici 0 = Ici 0 := by
    ext v
    exact ⟨fun h i => Subsingleton.elim (0 : Fin 1) i ▸ h, fun h => h 0⟩
  have hp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  let H (v : Fin 1 → ℝ) := F (v 0)
  have hc : Continuous H := hF.comp (continuous_apply 0)
  obtain ⟨B, hB⟩ := hB
  have hz' (n : Fin 1 → ℕ+) :
      ∫ v in Ici 0, Real.exp (-∑ i, ((n i : ℕ) : ℝ) * v i) * H v = 0 := by
    let a : PositiveShift := ⟨(n 0 : ℕ), Nat.cast_pos.mpr (n 0).pos⟩
    rw [← hI]
    simp only [Fin.sum_univ_one, ← neg_mul]
    change (∫ v in e ⁻¹' Ici 0, (fun s : ℝ => Real.exp (-(a : ℝ) * s) * F s) (e v)) = 0
    exact (hp.setIntegral_preimage_emb e.measurableEmbedding
      (fun s => Real.exp (-(a : ℝ) * s) * F s) (Ici 0)).trans (hz a)
  exact (SpontaneousStochasticity.Classical.laplace_transform_uniqueness
    1 H hc.continuousOn ⟨B, fun v _ => hB (v 0)⟩ hz') (x := fun _ => t) (fun _ => ht)

private theorem diss_pairing_of_killed_resolvent [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : Set.Ioi (0 : ℝ)) {L : Vec d → PathLaw d} (hL : IsViscousPathFamily hg j nu L)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : PositiveShift)
    (f g : Vec d →ᵇ ℝ) (u v : ScalarL2 (openCube z r))
    (hu : u =ᵐ[volume.restrict (openCube z r)] (f : Vec d → ℝ))
    (hv : v =ᵐ[volume.restrict (openCube z r)] (g : Vec d → ℝ)) :
    let G : TopologicalSpace.Opens (Vec d) := ⟨openCube z r, (killed_openCube_domain z r).isOpen⟩
    inner ℝ v (toL2 (killedResolvent hg j z r nu.property lam.property.le u)) =
      ∫ t in Ici (0 : ℝ), Real.exp (-(lam : ℝ) * t) *
        ∫ x in (G : Set (Vec d)), g x * pathTransition L G t.toNNReal f x
          (integrable_dissipation_path_transition L G t.toNNReal f x) := by
  dsimp only
  let Q := openCube z r
  let G : TopologicalSpace.Opens (Vec d) := ⟨Q, (killed_openCube_domain z r).isOpen⟩
  let μ : Measure (Vec d) := volume.restrict Q
  let σ : Measure ℝ := volume.restrict (Ici 0)
  let : IsFiniteMeasure μ := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  have huTop : MemLp u ∞ μ := (memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all μ f.norm_coe_le_norm)).ae_eq hu.symm
  let R := toL2 (killedResolvent hg j z r nu.property lam.property.le u)
  let S (t : ℝ) (x : Vec d) := pathTransition L G t.toNNReal f x
    (integrable_dissipation_path_transition L G t.toNNReal f x)
  let W (t : ℝ) := Real.exp (-(lam : ℝ) * t)
  let A (p : Vec d × ℝ) := W p.2 * (g p.1 * S p.2 p.1)
  obtain ⟨K, hK⟩ := hL.1
  have hS : Measurable (fun p : Vec d × ℝ => S p.2 p.1) :=
    (measurable_dissipation_path_transition L hK.1 G f).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hW : Continuous W := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hWint : Integrable W σ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos lam.property) 0)
  have hAi : Integrable A (μ.prod σ) := by
    refine ((integrable_const (μ := μ) (‖g‖ * ‖f‖)).mul_prod hWint).mono'
      ((hW.measurable.comp measurable_snd).mul
        ((g.continuous.measurable.comp measurable_fst).mul hS)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖W p.2 * (g p.1 * S p.2 p.1)‖ ≤ (‖g‖ * ‖f‖) * W p.2
    rw [norm_mul, norm_mul, Real.norm_eq_abs (W p.2), abs_of_nonneg (Real.exp_pos _).le,
      mul_comm (‖g‖ * ‖f‖) (W p.2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (g.norm_coe_le_norm _) (norm_dissipation_path_transition_le L G _ f _)
        (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  have hRep := (killedResolventRep_spec hd hg j z hr nu.property lam.property.le u huTop _).2 rfl
  change inner ℝ v R = ∫ t, W t * (∫ x, g x * S t x ∂μ) ∂σ
  calc
    inner ℝ v R = ∫ x, ∫ t, A (x, t) ∂σ ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv, hRep.2, ae_restrict_mem (μ := volume) G.isOpen.measurableSet]
        with x hx hRx hxQ
      change inner ℝ (v x) (R x) = _
      rw [Real.inner_apply, hx, hRx (subset_closure hxQ),
        diss_killed_laplace hd hg j nu hL z hr lam f u huTop hu hxQ, ← integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      exact mul_left_comm _ _ _
    _ = ∫ t, W t * (∫ x, g x * S t x ∂μ) ∂σ := by
      rw [← integral_prod A hAi, integral_prod_symm A hAi]
      simp_rw [A, integral_const_mul]

/-- The compact-test killed pairing is bounded and continuous in time. -/
theorem diss_killed_pairing_continuous_bounded {Q : Set (Vec d)}
    (G : TopologicalSpace.Opens (Vec d)) [IsFiniteMeasure (volume.restrict Q)]
    (L : Vec d → PathLaw d) (hL : Measurable L) (hQ : MeasurableSet Q) (hG : Q ⊆ G)
    (hstart : ∀ x, (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1)
    (f g : Vec d →ᵇ ℝ) (hf : tsupport f ⊆ G) :
    let F (t : ℝ≥0) := ∫ x in Q, g x *
      pathTransition L G t f x (integrable_dissipation_path_transition L G t f x)
    Continuous F ∧ ∀ t, ‖F t‖ ≤ ∫ _ in Q, ‖g‖ * ‖f‖ := by
  dsimp only
  have hb (t : ℝ≥0) (x : Vec d) :
      ‖g x * pathTransition L G t f x (integrable_dissipation_path_transition L G t f x)‖ ≤
        ‖g‖ * ‖f‖ := by
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (norm_dissipation_path_transition_le L G _ f _)
      (norm_nonneg _) (norm_nonneg _)
  refine ⟨?_, fun t => norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ (hb t))⟩
  apply continuous_of_dominated (bound := fun _ => ‖g‖ * ‖f‖)
  · intro t
    exact (g.continuous.measurable.mul
      ((measurable_dissipation_path_transition L hL G f).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact fun t => ae_of_all _ (hb t)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ := volume) hQ] with x hx
    apply continuous_const.mul (continuous_dissipation_path_transition L G f hf x ?_)
    have he : ∀ᵐ w : ContinuousPath (Vec d) ∂(L x).toMeasure, w 0 = x :=
      (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
        (ContinuousPath.continuous_eval (alpha := Vec d) 0).measurable measurable_const)).2 (hstart x)
    exact he.mono (fun w hw => show w 0 ∈ G from hw.symm ▸ hG hx)

/-- Opposite streams have adjoint killed transitions on compactly supported continuous
cube data. The cube may have any positive side. -/
theorem diss_killed_cube_duality (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : Set.Ioi (0 : ℝ)) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (t : ℝ≥0) (f g : Vec d →ᵇ ℝ) (hf : tsupport f ⊆ openCube z r)
    (hg' : tsupport g ⊆ openCube z r) :
    let G : TopologicalSpace.Opens (Vec d) := ⟨openCube z r, (killed_openCube_domain z r).isOpen⟩
    let L := livePathLawFor hd hg j nu
    let L' := livePathLawFor hd hg (killedNegateSample j) nu
    (∫ x in (G : Set (Vec d)), g x * pathTransition L G t f x
      (integrable_dissipation_path_transition L G t f x)) =
    ∫ x in (G : Set (Vec d)), f x * pathTransition L' G t g x
      (integrable_dissipation_path_transition L' G t g x) := by
  dsimp only
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  let Q := openCube z r
  let G : TopologicalSpace.Opens (Vec d) := ⟨Q, (killed_openCube_domain z r).isOpen⟩
  let μ : Measure (Vec d) := volume.restrict Q
  let : IsFiniteMeasure μ := (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
  let L := livePathLawFor hd hg j nu
  let L' := livePathLawFor hd hg (killedNegateSample j) nu
  have hL := livePathLawFor_isViscousPathFamily hd hg j nu
  have hL' := livePathLawFor_isViscousPathFamily hd hg (killedNegateSample j) nu
  let F (s : ℝ≥0) := ∫ x, g x * pathTransition L G s f x
    (integrable_dissipation_path_transition L G s f x) ∂μ
  let H (s : ℝ≥0) := ∫ x, f x * pathTransition L' G s g x
    (integrable_dissipation_path_transition L' G s g x) ∂μ
  obtain ⟨K, hK⟩ := hL.1
  obtain ⟨K', hK'⟩ := hL'.1
  obtain ⟨hcF, hbF⟩ := diss_killed_pairing_continuous_bounded G L hK.1
    G.isOpen.measurableSet (Subset.rfl) hK.2.2.1 f g hf
  obtain ⟨hcH, hbH⟩ := diss_killed_pairing_continuous_bounded G L' hK'.1
    G.isOpen.measurableSet (Subset.rfl) hK'.2.2.1 g f hg'
  let A (s : ℝ) := F s.toNNReal - H s.toNNReal
  have hcont : Continuous A := (hcF.comp continuous_real_toNNReal).sub
    (hcH.comp continuous_real_toNNReal)
  have hbound : ∃ B, ∀ s, |A s| ≤ B := by
    refine ⟨(∫ _ : Vec d, ‖g‖ * ‖f‖ ∂μ) + (∫ _ : Vec d, ‖f‖ * ‖g‖ ∂μ), fun s => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (hbF s.toNNReal) (hbH s.toNNReal))
  have hzero (lam : PositiveShift) : ∫ s in Ici 0, Real.exp (-(lam : ℝ) * s) * A s = 0 := by
    have hu : MemLp (f : Vec d → ℝ) 2 μ := MemLp.of_bound f.continuous.aestronglyMeasurable
      ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
    have hv : MemLp (g : Vec d → ℝ) 2 μ := MemLp.of_bound g.continuous.aestronglyMeasurable
      ‖g‖ (ae_of_all _ g.norm_coe_le_norm)
    let u : ScalarL2 Q := hu.toLp f
    let v : ScalarL2 Q := hv.toLp g
    obtain ⟨U, hU, hUw⟩ := killedResolvent_exists_weak_lift hg j z r nu.property lam.property.le u
    obtain ⟨V, hV, hVw⟩ := killedResolvent_exists_weak_lift hg (killedNegateSample j)
      z r nu.property lam.property.le v
    simp only [killed_anchoredStream_negate, ← sub_eq_add_neg] at hVw
    have hp := (killedWeak_adjoint_pairing
      (ae_of_all _ (killed_anchoredStream_skew hg j)) u v U V hUw hVw).symm
    rw [← toL2_ofH10Function U, ← toL2_ofH10Function V, hU, hV] at hp
    have hF := diss_pairing_of_killed_resolvent hd hg j nu hL z hr lam f g u v
      hu.coeFn_toLp hv.coeFn_toLp
    have hH := diss_pairing_of_killed_resolvent hd hg (killedNegateSample j) nu hL' z hr lam g f v u
      hv.coeFn_toLp hu.coeFn_toLp
    rw [hF, hH] at hp
    have hExp : IntegrableOn (fun s : ℝ => Real.exp (-(lam : ℝ) * s)) (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos lam.property) 0)
    have hInt (B : ℝ≥0 → ℝ) (hc : Continuous B) {C : ℝ} (hb' : ∀ s, ‖B s‖ ≤ C) :
        IntegrableOn (fun s : ℝ => Real.exp (-(lam : ℝ) * s) * B s.toNNReal) (Ici 0) :=
      (hExp.mul_const C).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hc.comp continuous_real_toNNReal)).aestronglyMeasurable)
        (ae_of_all _ fun s => by
          rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (hb' _) (Real.exp_pos _).le)
    simp only [A, mul_sub]
    rw [integral_sub (hInt F hcF hbF) (hInt H hcH hbH)]
    exact sub_eq_zero.mpr hp
  have h : A (t : ℝ) = 0 := diss_laplace_zero hcont hbound hzero t.property
  exact sub_eq_zero.mp (show F t - H t = 0 by simpa only [A, Real.toNNReal_coe] using h)

end SpontaneousStochasticity.Invariance
