module

public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Weighted.Local
import SpontaneousStochasticity.Deductions.Weighted.Continuity
import SpontaneousStochasticity.PathResults.Weighted.Restriction
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Energyform.LaplacePairing
import SpontaneousStochasticity.Energyform.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported

/-! # The whole-space inequality by approximation of the load -/

public section

namespace SpontaneousStochasticity.Deductions.Weighted

open Homogenization MeasureTheory Filter Set TopologicalSpace
open PathResults PathResults.Weighted Interfaces.Energyform MarkovProcess.Semigroup Energyform
open scoped ENNReal NNReal Topology BoundedContinuousFunction Distributions RealInnerProductSpace

variable {d : ℕ} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32} {j : OmegaReg d γ}
  {ν : Ioi (0 : ℝ)} {lam : ℝ}

private noncomputable abbrev WholeScalar (d : ℕ) := ScalarL2 (univ : Set (Vec d))
private noncomputable abbrev WholeGrad (d : ℕ) :=
  Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))

private theorem path_linf (hLaws : viscousLawsStmt) (hInvariant : Interfaces.Invariance.dissInvarianceIiStmt)
    (hResolvent : dissResolventStmt) (hd : 2 ≤ d) (hlam : 0 < lam)
    {f : WholeScalar d} {u : WholeScalar d × WholeGrad d}
    (hu : isWholeSpaceWeakResolvent hg j ν lam f u)
    (B : Vec d →ᵇ ℝ) (hB : (⇑B) =ᵐ[volume] ⇑f) :
    MemLp (⇑u.1) ∞ volume := by
  let L := Viscous.livePathLawFor hd hg j ν
  obtain ⟨K, hK⟩ := ((hLaws.2 d hd γ hg ν).2 j).1.1
  have hL : Measurable L := hK.1
  obtain ⟨S, hS, _⟩ := (hInvariant.2 d hd γ hg).1 j ν
  let shift : PositiveShift := ⟨lam, hlam⟩
  have hRep : u.1 = S.resolvent shift f :=
    (hResolvent.2.1 d hd γ hg j ν lam hlam f u hu S hS).2.trans (S.resolvent_apply shift f).symm
  let U := energyform_pathLaplace L ⊤ shift B
  have hTop : MemLp U ∞ volume := memLp_top_of_bound
    (measurable_energyform_pathLaplace L hL ⊤ shift B).aestronglyMeasurable _
    (Eventually.of_forall (norm_energyform_pathLaplace_le L ⊤ shift B))
  refine hTop.ae_eq (ae_eq_of_integral_contDiff_smul_eq
    (hTop.locallyIntegrable (by simp)) ((whole_mem u.1).locallyIntegrable (by norm_num)) ?_)
  intro g hgs hgc
  let φ : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨g, hgs, hgc, subset_univ _⟩
  have hp := energyform_resolvent_path_pairing L hL S hS shift B f hB φ
  rw [← hRep, energyform_testL2_pairing] at hp
  calc
    _ = ∫ x, φ x * U x := rfl
    _ = ∫ x, u.1 x * φ x := hp.symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

private theorem solution_sub {f g : WholeScalar d} {u v : WholeScalar d × WholeGrad d}
    (hu : isWholeSpaceWeakResolvent hg j ν lam f u)
    (hv : isWholeSpaceWeakResolvent hg j ν lam g v) :
    isWholeSpaceWeakResolvent hg j ν lam (f - g) (u - v) := by
  let U := (u.1, wholeGradientIso.symm u.2)
  let V := (v.1, wholeGradientIso.symm v.2)
  have he : isWholeSpaceWeakResolvent hg j ν lam f (U.1, wholeGradientIso U.2) := by
    simpa only [U, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta] using hu
  have he' : isWholeSpaceWeakResolvent hg j ν lam g (V.1, wholeGradientIso V.2) := by
    simpa only [V, LinearIsometryEquiv.apply_symm_apply, Prod.mk.eta] using hv
  have huv : u - v = (u.1 - v.1, u.2 - v.2) := Prod.ext rfl rfl
  rw [huv]
  simpa only [U, V, Prod.fst_sub, Prod.snd_sub, map_sub, LinearIsometryEquiv.apply_symm_apply,
    Prod.mk.eta] using wholeWeakResolvent_sub he he'

private theorem energy_bound (hEnergy : dissResolventEnergyStmt) (hd : 2 ≤ d) (hlam : 0 < lam)
    {f : WholeScalar d} {u : WholeScalar d × WholeGrad d}
    (hu : isWholeSpaceWeakResolvent hg j ν lam f u) :
    ‖u‖ ≤ (min lam ν.1)⁻¹ * ‖f‖ := by
  have h := hEnergy d hd γ hg j ν lam hlam f u hu
  have hi : (∫ x, f x * u.1 x) = inner ℝ f u.1 := by
    rw [scalarInner_eq_integral, Measure.restrict_univ]
  rw [hi] at h
  have hpos : 0 < min lam ν.1 := lt_min hlam ν.property
  have hleft : min lam ν.1 * ‖u‖ ^ 2 ≤ lam * ‖u.1‖ ^ 2 + ν.1 * ‖u.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases le_total ‖u.1‖ ‖u.2‖ with h12 | h21
    · rw [max_eq_right h12]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg hlam.le (sq_nonneg _)))
    · rw [max_eq_left h21]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg ν.property.le (sq_nonneg _)))
  have hright : inner ℝ f u.1 ≤ ‖f‖ * ‖u‖ :=
    (real_inner_le_norm f u.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  have hbound := hleft.trans (h.le.trans hright)
  rcases (norm_nonneg u).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg _)
  · apply (le_inv_mul_iff₀ hpos).mpr
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hbound]

private theorem solution_tendsto (hEnergy : dissResolventEnergyStmt) (hd : 2 ≤ d) (hlam : 0 < lam)
    {f : WholeScalar d} {u : WholeScalar d × WholeGrad d}
    (hu : isWholeSpaceWeakResolvent hg j ν lam f u)
    {F : ℕ → WholeScalar d} (hF : Tendsto F atTop (𝓝 f))
    {U : ℕ → WholeScalar d × WholeGrad d}
    (hU : ∀ n, isWholeSpaceWeakResolvent hg j ν lam (F n) (U n)) :
    Tendsto U atTop (𝓝 u) := by
  have hdiff : Tendsto (fun n => ‖F n - f‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hF
  apply tendsto_sub_nhds_zero_iff.1
  apply squeeze_zero_norm (fun n => energy_bound hEnergy hd hlam (solution_sub (hU n) hu))
  simpa only [mul_zero] using hdiff.const_mul (min lam ν.1)⁻¹

variable {Q : Set (Vec d)} {W η : Vec d → ℝ}

/-- The whole-space inequality of Lemma 8.6 for every square-integrable
load. Restriction to the cube leaves the trace of the solution arbitrary. -/
theorem whole_formula [NeZero d]
    (hLaws : viscousLawsStmt) (hInvariant : Interfaces.Invariance.dissInvarianceIiStmt)
    (hResolvent : dissResolventStmt) (hd : 2 ≤ d) (hlam : 0 < lam)
    (hQ : IsOpenBoundedConvexDomain Q)
    (hη : MemLp η ∞ (volume.restrict Q)) (hpos : ∀ᵐ x ∂volume.restrict Q, 0 ≤ η x)
    (hW : represents Q ν (2 * lam) (-(anchoredStream hg j)) η W)
    (f : ScalarL2 (univ : Set (Vec d))) :
    let solution := isWholeSpaceWeakResolvent hg j ν lam f
    (∃ p, solution p) ∧ ∀ p, solution p →
      weightedFormula Q ν W η f p.1 (fun x => WithLp.ofLp (p.2 x)) false := by
  let k := anchoredStream hg j
  have hk : ∀ x, matTranspose (k x) = -k x := Resolvent.killed_anchoredStream_skew hg j
  have hkc : Continuous k := Resolvent.killed_anchoredStream_continuous hg j
  have hw := weight_memLp hQ ν.property hlam hk hη hW
  have hle : volume.restrict Q ≤ (1 : ℝ≥0∞) • volume.restrict (univ : Set (Vec d)) := by
    rw [one_smul, Measure.restrict_univ]
    exact Measure.restrict_le_self
  let R : WholeScalar d →L[ℝ] ScalarL2 Q := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  let G : WholeGrad d →L[ℝ] HilbertVectorL2 Q := LpToLpRestrictCLM _ _ ℝ volume 2 Q
  let classes (g : WholeScalar d) (q : WholeScalar d × WholeGrad d) :
      ScalarL2 Q × ScalarL2 Q × HilbertVectorL2 Q := (R g, R q.1, G q.2)
  have bridge (g : WholeScalar d) (q : WholeScalar d × WholeGrad d) :
      weightedFormula Q ν W η g q.1 (fun x => WithLp.ofLp (q.2 x)) false ↔
        0 ≤ energyBalance ν hw hη (classes g q) := by
    exact formula_iff_balance ν hw hη (p := classes g q)
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle g)
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle q.1)
      (LpToLpRestrictCLM_coeFn ℝ Q q.2) false
  obtain ⟨u, hu, huniq⟩ := hResolvent.1 d hd γ hg j ν lam hlam f
  refine ⟨⟨u, hu⟩, fun p hp => ?_⟩
  rw [huniq p hp]
  apply (bridge f u).mpr
  obtain ⟨F, hF, hsmooth⟩ := exists_smooth_loads f
  choose U hU using fun n => (hResolvent.1 d hd γ hg j ν lam hlam (F n)).exists
  have hbounded (n : ℕ) : 0 ≤ energyBalance ν hw hη (classes (F n) (U n)) := by
    obtain ⟨g, hgRep, hgc, hgs⟩ := hsmooth n
    let B : Vec d →ᵇ ℝ := ofCompactSupport g hgs.continuous hgc
    have hB : (⇑B) =ᵐ[volume] ⇑(F n) := by
      change g =ᵐ[volume] ⇑(F n)
      simpa only [Measure.restrict_univ] using hgRep.symm
    have hTop := path_linf hLaws hInvariant hResolvent hd hlam (hU n) B hB
    obtain ⟨v, hv, hgrad, he⟩ := whole_restriction hd hg j ν lam (F n) (U n) (hU n) hQ
    have hvTop : MemLp (⇑v) ∞ (volume.restrict Q) := by
      rw [show (⇑v) = v.toFun from rfl, hv]
      exact hTop.restrict Q
    have hvFormula := bounded_formula hQ ν.property hlam hk hkc hη hpos hW
      ((whole_mem (F n)).restrict Q) v he hvTop false (by simp)
    rw [hv, hgrad] at hvFormula
    exact (bridge (F n) (U n)).mp hvFormula
  have hUlim := solution_tendsto hResolvent.2.2 hd hlam hu hF hU
  have hclasses : Tendsto (fun n => classes (F n) (U n)) atTop (𝓝 (classes f u)) :=
    ((R.continuous.tendsto f).comp hF).prodMk_nhds
      (((R.continuous.tendsto u.1).comp (continuous_fst.tendsto u |>.comp hUlim)).prodMk_nhds
        ((G.continuous.tendsto u.2).comp (continuous_snd.tendsto u |>.comp hUlim)))
  exact ge_of_tendsto (((continuous_energyBalance ν hw hη).tendsto _).comp hclasses)
    (Eventually.of_forall hbounded)

end SpontaneousStochasticity.Deductions.Weighted
