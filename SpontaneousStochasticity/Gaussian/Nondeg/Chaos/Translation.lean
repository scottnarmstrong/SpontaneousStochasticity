module

public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Isometry
public import SpontaneousStochasticity.Gaussian.Nondeg.Chaos.Koopman
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel

/-!
# Translation in the first-chaos representation

A field translated by z shifts its evaluation points by z and its integral
probes by −z. Both operations translate the spatial noise tests by −z.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Probability.Stationary
open Homogenization MeasureTheory
open scoped ContDiff

variable {d : ℕ} {psi : Vec d → ℝ}

private theorem chaosSpatialShift_measurePreserving (z : Vec d) :
    MeasurePreserving (fun x => x - z) (volume : Measure (Vec d)) volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure (Vec d)) (-z)

private noncomputable def chaosSpatialShift (z : Vec d) :
    GaussianSpatialL2 d →ₗᵢ[ℝ] GaussianSpatialL2 d :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (chaosSpatialShift_measurePreserving z)

private theorem chaosTranslation_measurePreserving (z : Vec d) :
    MeasurePreserving (fun q : (Fin d × Fin d) × Vec d => (q.1, q.2 - z))
      ((Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d)))
      ((Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))) :=
  (MeasurePreserving.id _).prod (chaosSpatialShift_measurePreserving z)

/-- The spatial translation in the noise representation. -/
noncomputable def chaosTranslation (z : Vec d) :
    GaussianNoiseSpatialL2 d →ₗᵢ[ℝ] GaussianNoiseSpatialL2 d :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (chaosTranslation_measurePreserving z)

theorem ae_chaosTranslation (z : Vec d) (f : GaussianNoiseSpatialL2 d) :
    chaosTranslation z f =ᵐ[(Measure.count : Measure (Fin d × Fin d)).prod (volume : Measure (Vec d))]
      fun q => f (q.1, q.2 - z) :=
  Lp.coeFn_compMeasurePreserving f (chaosTranslation_measurePreserving z)

private theorem chaosTranslation_test (z : Vec d) (i k : Fin d) (f : GaussianSpatialL2 d) :
    chaosTranslation z (chaosSpatialTest i k f) = chaosSpatialTest i k (chaosSpatialShift z f) := by
  have h₁ := (chaosTranslation_measurePreserving z).quasiMeasurePreserving.ae
    (ae_chaosSpatialTest i k f)
  have h₂ := (Measure.quasiMeasurePreserving_snd
    (μ := (Measure.count : Measure (Fin d × Fin d)))).ae (Lp.coeFn_compMeasurePreserving f (chaosSpatialShift_measurePreserving z))
  apply Lp.ext
  filter_upwards [ae_chaosTranslation z (chaosSpatialTest i k f), h₁, h₂,
    ae_chaosSpatialTest i k (chaosSpatialShift z f)] with q h0 h1 h2 h3
  change chaosSpatialShift z f q.2 = f (q.2 - z) at h2
  rw [h0, h1, h3, h2]

private theorem chaosSpatialShift_profile (hpsi : IsShellProfile d psi) (x z : Vec d) :
    chaosSpatialShift z (profileTranslateLp hpsi x) = profileTranslateLp hpsi (x + z) := by
  have hp := chaosSpatialShift_measurePreserving z
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (profileTranslateLp hpsi x) hp,
    hp.quasiMeasurePreserving.ae (profileTranslateLp_coeFn hpsi x),
    profileTranslateLp_coeFn hpsi (x + z)] with u h1 h2 h3
  refine h1.trans (h2.trans (?_ : psi (x - (u - z)) = _))
  rw [h3]
  congr 1
  abel

private theorem chaosSpatialShift_probe (hpsi : IsShellProfile d psi) (z : Vec d)
    {h : Vec d → ℝ} :
    chaosSpatialShift z (gaussianProfileProbeTest hpsi h) =
      gaussianProfileProbeTest hpsi (fun y => h (y - z)) := by
  rw [gaussianProfileProbeTest, gaussianProfileProbeTest, ← LinearIsometry.integral_comp_comm]
  have hcomp := (measurePreserving_add_right (volume : Measure (Vec d)) z).integral_comp
    (Homeomorph.addRight z).measurableEmbedding
    (fun y => h (y - z) • profileTranslateLp hpsi y)
  rw [← hcomp]
  apply integral_congr_ae
  filter_upwards with x
  change chaosSpatialShift z (h x • profileTranslateLp hpsi x) =
    h (x + z - z) • profileTranslateLp hpsi (x + z)
  rw [map_smul, chaosSpatialShift_profile, add_sub_cancel_right]

/-- ABK's Koopman action restricted to the first chaos. -/
noncomputable def firstChaosKoopman (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (z : Vec d) : firstChaos hpsi gamma a →ₗᵢ[ℝ] firstChaos hpsi gamma a := by
  let := gaussianChaos_invariant hpsi gamma a
  exact
    { toFun := fun f => ⟨koopman z f.1, koopman_firstChaos hpsi gamma a z f.2⟩
      map_add' := fun f g => Subtype.ext (map_add (koopman z) f.1 g.1)
      map_smul' := fun c f => Subtype.ext (map_smul (koopman z) c f.1)
      norm_map' := fun f => (koopman z).norm_map f.1 }

theorem coe_firstChaosKoopman (hpsi : IsShellProfile d psi) (gamma a : ℝ) (z : Vec d)
    (f : firstChaos hpsi gamma a) :
    letI := gaussianChaos_invariant hpsi gamma a
    (firstChaosKoopman hpsi gamma a z f).1 = koopman z f.1 := by
  let := gaussianChaos_invariant hpsi gamma a
  unfold firstChaosKoopman
  rfl

private theorem chaosIsometry_koopman_point (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (z x : Vec d) (i k : Fin d) :
    let f : firstChaos hpsi gamma a :=
      ⟨gaussianChaosPoint hpsi gamma a x i k, gaussianChaosPoint_mem_firstChaos hpsi gamma a x i k⟩
    chaosIsometry hpsi gamma a (firstChaosKoopman hpsi gamma a z f) =
      chaosTranslation z (chaosIsometry hpsi gamma a f) := by
  intro f
  have he : firstChaosKoopman hpsi gamma a z f =
      ⟨gaussianChaosPoint hpsi gamma a (x + z) i k,
        gaussianChaosPoint_mem_firstChaos hpsi gamma a (x + z) i k⟩ :=
    Subtype.ext ((coe_firstChaosKoopman hpsi gamma a z f).trans
      (koopman_gaussianChaosPoint hpsi gamma a z x i k))
  dsimp only [f] at he ⊢
  rw [he, chaosIsometry_point, chaosIsometry_point, map_smul, chaosTranslation_test,
    chaosSpatialShift_profile]

private theorem chaosIsometry_koopman_entry (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (z : Vec d) (i k : Fin d) {h : Vec d → ℝ} (hc : ContDiff ℝ ∞ h) (hp : IsProbeR h) :
    let f : firstChaos hpsi gamma a :=
      ⟨gaussianChaosEntry hpsi gamma a i k hp, gaussianChaosEntry_mem_firstChaos hpsi gamma a i k hc hp⟩
    chaosIsometry hpsi gamma a (firstChaosKoopman hpsi gamma a z f) =
      chaosTranslation z (chaosIsometry hpsi gamma a f) := by
  intro f
  obtain ⟨hc', hp'⟩ := gaussianChaos_probe_sub z hc hp
  have he : firstChaosKoopman hpsi gamma a z f =
      ⟨gaussianChaosEntry hpsi gamma a i k hp',
        gaussianChaosEntry_mem_firstChaos hpsi gamma a i k hc' hp'⟩ :=
    Subtype.ext ((coe_firstChaosKoopman hpsi gamma a z f).trans
      (koopman_gaussianChaosEntry hpsi gamma a z i k hp hp'))
  dsimp only [f] at he ⊢
  rw [he, chaosIsometry_entry hpsi gamma a i k hc' hp',
    chaosIsometry_entry hpsi gamma a i k hc hp, map_smul, chaosTranslation_test,
    chaosSpatialShift_probe]

/-- The first-chaos isometry intertwines the Koopman action and spatial translation by −z. -/
theorem chaosIsometry_koopman (hpsi : IsShellProfile d psi) (gamma a : ℝ)
    (z : Vec d) (f : firstChaos hpsi gamma a) :
    chaosIsometry hpsi gamma a (firstChaosKoopman hpsi gamma a z f) =
      chaosTranslation z (chaosIsometry hpsi gamma a f) := by
  let S := firstChaos hpsi gamma a
  let I := (chaosIsometry hpsi gamma a).toContinuousLinearMap
  let U := (firstChaosKoopman hpsi gamma a z).toContinuousLinearMap
  let T := (chaosTranslation z).toContinuousLinearMap
  let A := I.comp (U.comp S.orthogonalProjectionOnto)
  let B := T.comp (I.comp S.orthogonalProjectionOnto)
  have hspan : firstChaos hpsi gamma a ≤ A.eqLocus B := by
    refine Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 ?_) (A.isClosed_eqLocus B)
    rintro _ (⟨x, i, k, rfl⟩ | ⟨i, k, h, hc, hp, rfl⟩)
    · let g : S := ⟨gaussianChaosPoint hpsi gamma a x i k,
        gaussianChaosPoint_mem_firstChaos hpsi gamma a x i k⟩
      change I (U (S.orthogonalProjectionOnto (g : Lp ℝ 2 _))) =
        T (I (S.orthogonalProjectionOnto (g : Lp ℝ 2 _)))
      rw [S.orthogonalProjectionOnto_mem_subspace_eq_self g]
      exact chaosIsometry_koopman_point hpsi gamma a z x i k
    · let g : S := ⟨gaussianChaosEntry hpsi gamma a i k hp,
        gaussianChaosEntry_mem_firstChaos hpsi gamma a i k hc hp⟩
      change I (U (S.orthogonalProjectionOnto (g : Lp ℝ 2 _))) =
        T (I (S.orthogonalProjectionOnto (g : Lp ℝ 2 _)))
      rw [S.orthogonalProjectionOnto_mem_subspace_eq_self g]
      exact chaosIsometry_koopman_entry hpsi gamma a z i k hc hp
  have he := hspan f.2
  change I (U (S.orthogonalProjectionOnto (f : Lp ℝ 2 _))) =
    T (I (S.orthogonalProjectionOnto (f : Lp ℝ 2 _))) at he
  rw [S.orthogonalProjectionOnto_mem_subspace_eq_self f] at he
  exact he

end SpontaneousStochasticity.Gaussian
