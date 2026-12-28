module

public import SpontaneousStochasticity.Interfaces.Energyform
public import Homogenization.Sobolev.Foundations.H1Graph.Graph
import SpontaneousStochasticity.Viscous.Data.Series
import SpontaneousStochasticity.Resolvent.Energy

/-! # Continuous linear tests for the whole-space weak equation -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization Interfaces.Energyform MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal RealInnerProductSpace

variable {d : ℕ}

private theorem exists_lpMeasureIso {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ μ' : Measure α} (h : μ = μ') :
    ∃ e : Lp E 2 μ ≃ₗᵢ[ℝ] Lp E 2 μ', ∀ v, (⇑(e v)) =ᵐ[μ'] (⇑v) := by
  subst μ'
  exact ⟨LinearIsometryEquiv.refl ℝ (Lp E 2 μ), fun _ => .rfl⟩

/-- Identify the two whole-space gradient carriers by the equality of
Lebesgue measure and its restriction to the whole space. The map is chosen
from an existence statement: a transport along the equality would make the
kernel compare the two measures by unfolding them. -/
noncomputable def wholeGradientIso :
    HilbertVectorL2 (Set.univ : Set (Vec d)) ≃ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)) :=
  (exists_lpMeasureIso Measure.restrict_univ).choose

theorem wholeGradientIso_ae (v : HilbertVectorL2 (Set.univ : Set (Vec d))) :
    ⇑(wholeGradientIso v) =ᵐ[volume] ⇑v :=
  (exists_lpMeasureIso Measure.restrict_univ).choose_spec v

private theorem energyform_hasWeakGradient_congr
    {u : Vec d → ℝ} {D E : Vec d → Vec d}
    (hDE : D =ᵐ[volume.restrict Set.univ] E) (hD : HasWeakGradientOn Set.univ u D) :
    HasWeakGradientOn Set.univ u E := by
  intro i φ hφs hφc hφU
  rw [← integral_congr_ae (hDE.mono fun x hx => congrArg (fun y : Vec d => y i * φ x) hx)]
  exact hD i φ hφs hφc hφU

/-- A value and gradient pair satisfies the weak gradient identity exactly
when its restricted-measure class belongs to the Sobolev graph. -/
theorem wholeWeakGradient_iff_graph
    (z : ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 (Set.univ : Set (Vec d))) :
    HasWeakGradientOn Set.univ (⇑z.1) (fun x => WithLp.ofLp (wholeGradientIso z.2 x)) ↔
      z ∈ h1GraphClosedSubmodule (U := Set.univ) := by
  have he : (fun x => WithLp.ofLp (wholeGradientIso z.2 x)) =ᵐ[volume.restrict Set.univ]
      (fun x => WithLp.ofLp (z.2 x)) := by
    have e : (fun x => WithLp.ofLp (wholeGradientIso z.2 x)) =ᵐ[volume]
        (fun x => WithLp.ofLp (z.2 x)) :=
      (wholeGradientIso_ae z.2).mono (fun _ hx => congrArg WithLp.ofLp hx)
    simpa only [Measure.restrict_univ] using e
  constructor
  · intro h
    let u : H1Function (Set.univ : Set (Vec d)) :=
      { toFun := z.1
        grad := fun x => WithLp.ofLp (z.2 x)
        memL2 := Lp.memLp z.1
        gradMemL2 := fun i =>
          let L := (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
          L.comp_memLp' (Lp.memLp z.2)
        hasWeakGradient := energyform_hasWeakGradient_congr he h }
    have hu : u.toScalarL2 = z.1 := Lp.toLp_coeFn z.1 (Lp.memLp z.1)
    have hD : u.gradToHilbertVectorL2 = z.2 := by
      apply Lp.ext
      exact u.coeFn_gradToHilbertVectorL2
    simpa only [hu, hD] using h1_pair_mem_h1GraphClosedSubmodule u
  · intro hz
    let u := toH1FunctionOfMemH1Graph z hz
    have hD := coeFn_hilbertVectorL2ToVectorL2 (f := z.2)
    exact energyform_hasWeakGradient_congr (hD.trans he.symm) u.hasWeakGradient

variable {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (nu : {v : ℝ // 0 < v})

private noncomputable def adjointTestField (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) (x : Vec d) : Vec d :=
  matVecMul (nu.1 • (1 : Mat d) - anchoredStream hg j x)
    (fun i => fderiv ℝ (⇑φ) x (basisVec i))

private theorem adjointTestField_mem (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    MemVectorL2 Set.univ (adjointTestField hg j nu φ) := by
  let a (x : Vec d) := nu.1 • (1 : Mat d) - anchoredStream hg j x
  have ha : Continuous a := continuous_const.sub (Viscous.anchoredStream_continuous hg j)
  have hc : Continuous (adjointTestField hg j nu φ) := by
    apply continuous_pi
    intro i
    unfold adjointTestField matVecMul
    exact continuous_finsetSum _ fun k _ =>
      (((continuous_apply k).comp ((continuous_apply i).comp ha))).mul
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcomp : HasCompactSupport (adjointTestField hg j nu φ) := by
    apply HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
    intro x hx
    by_contra ht
    apply hx
    unfold adjointTestField
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) ht]
    simp only [zero_apply, ← Pi.zero_def, matVecMul_zero]
  exact (hc.memLp_of_hasCompactSupport hcomp).restrict _

/-- The compact smooth test considered as a scalar L² datum. -/
@[expose] noncomputable def energyform_testL2 (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ScalarL2 (Set.univ : Set (Vec d)) :=
  ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict Set.univ).toLp φ

theorem energyform_testL2_pairing (φ : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (v : ScalarL2 (Set.univ : Set (Vec d))) :
    inner ℝ v (energyform_testL2 φ) = ∫ x, v x * φ x := by
  rw [scalarInner_eq_integral, Measure.restrict_univ]
  apply integral_congr_ae
  have h : (⇑(energyform_testL2 φ)) =ᵐ[volume.restrict Set.univ] ⇑φ := MemLp.coeFn_toLp _
  have hvol : (⇑(energyform_testL2 φ)) =ᵐ[volume] ⇑φ := by
    simpa only [Measure.restrict_univ] using h
  filter_upwards [hvol] with x hx
  rw [hx]

/-- The discounted weak form against a fixed compact smooth test is a continuous
linear functional of the two L² classes. -/
noncomputable def energyform_testCLM (lam : ℝ) (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    (ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 (Set.univ : Set (Vec d))) →L[ℝ] ℝ :=
  lam • ((InnerProductSpace.toDual ℝ _ (energyform_testL2 φ)).comp
      (ContinuousLinearMap.fst ℝ _ _)) +
    ((InnerProductSpace.toDual ℝ _ (toHilbertVectorL2OfVecField (adjointTestField_mem hg j nu φ))).comp
      (ContinuousLinearMap.snd ℝ _ _))

theorem energyform_testCLM_apply (lam : ℝ) (φ : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (z : ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 (Set.univ : Set (Vec d))) :
    energyform_testCLM hg j nu lam φ z = lam * (∫ x, z.1 x * φ x) +
      (∫ x, vecDot (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x)
        (WithLp.ofLp (wholeGradientIso z.2 x))) (fun i => fderiv ℝ (⇑φ) x (basisVec i))) := by
  simp only [energyform_testCLM, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  change lam * inner ℝ (energyform_testL2 φ) z.1 +
    inner ℝ (toHilbertVectorL2OfVecField (adjointTestField_mem hg j nu φ)) z.2 = _
  rw [← real_inner_comm (energyform_testL2 φ) z.1, energyform_testL2_pairing,
    ← real_inner_comm (toHilbertVectorL2OfVecField _) z.2, L2.inner_def]
  simp only [volumeMeasureOn, Measure.restrict_univ]
  congr 1
  apply integral_congr_ae
  have ht := coeFn_toHilbertVectorL2OfVecField (adjointTestField_mem hg j nu φ)
  have ht' : ⇑(toHilbertVectorL2OfVecField (adjointTestField_mem hg j nu φ)) =ᵐ[volume]
      hilbertifyVecField (adjointTestField hg j nu φ) := by
    simpa only [volumeMeasureOn, Measure.restrict_univ] using ht
  filter_upwards [ht', wholeGradientIso_ae z.2] with x hx hz
  rw [hx, hz, HilbertVec.inner_def, hilbertifyVecField]
  change vecDot (WithLp.ofLp (z.2 x)) (adjointTestField hg j nu φ x) = _
  rw [vecDot_comm (WithLp.ofLp (z.2 x))]
  exact (Resolvent.killedWeak_flux_transpose (Viscous.anchoredStream_skew hg j x)
    nu.1 (WithLp.ofLp (z.2 x)) _).symm

theorem wholeWeakResolvent_iff_tests (lam : ℝ)
    (f : ScalarL2 (Set.univ : Set (Vec d)))
    (z : ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 (Set.univ : Set (Vec d))) :
    isWholeSpaceWeakResolvent hg j nu lam f (z.1, wholeGradientIso z.2) ↔
      z ∈ h1GraphClosedSubmodule (U := Set.univ) ∧
        ∀ φ : 𝓓((⊤ : Opens (Vec d)), ℝ),
          energyform_testCLM hg j nu lam φ z = inner ℝ f (energyform_testL2 φ) := by
  unfold isWholeSpaceWeakResolvent
  simp only [wholeWeakGradient_iff_graph, energyform_testCLM_apply, energyform_testL2_pairing]

end SpontaneousStochasticity.Energyform
