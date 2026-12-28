module

public import SpontaneousStochasticity.Energyform.CubeLimits
public import SpontaneousStochasticity.Energyform.LaplacePairing
import SpontaneousStochasticity.Invariance.KilledLaplace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Identification of the cubic weak limit with the path resolvent -/

public section

namespace SpontaneousStochasticity.Energyform

open DivergenceFormProcess.Form Homogenization Interfaces.Energyform
open MarkovProcess.Semigroup MeasureTheory Resolvent Set TopologicalSpace Filter
open scoped BoundedContinuousFunction Distributions ENNReal NNReal RealInnerProductSpace Topology

variable {d : ℕ} {gamma : ℝ} (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (lam : PositiveShift)

theorem energyform_killed_zeroExtend_ae [NeZero d] {r : ℝ} (hr : 0 < r)
    (f : Vec d →ᵇ ℝ) (F : ScalarL2 (Set.univ : Set (Vec d)))
    (hF : (⇑f) =ᵐ[volume] ⇑F)
    (u : H10Function (openCube (0 : Vec d) r))
    (hu : ZeroTraceSobolev.ofH10Function u =
      killedResolvent hg j 0 r nu.property lam.property.le (energyform_restrictLoad F (openCube 0 r))) :
    let Q := openCube (0 : Vec d) r
    let G : Opens (Vec d) := ⟨Q, (killed_openCube_domain 0 r).isOpen⟩
    let w := energyform_zeroExtend G.isOpen.measurableSet u
    ⇑w.toScalarL2 =ᵐ[volume] Q.indicator (energyform_pathLaplace
      (Viscous.livePathLawFor hd hg j nu) G lam f) := by
  dsimp only
  let Q := openCube (0 : Vec d) r
  let G : Opens (Vec d) := ⟨Q, (killed_openCube_domain 0 r).isOpen⟩
  let w := energyform_zeroExtend G.isOpen.measurableSet u
  let FQ := energyform_restrictLoad F Q
  have hdata : ⇑FQ =ᵐ[volume.restrict Q] ⇑f :=
    (energyform_restrictLoad_ae F Q).trans (ae_mono Measure.restrict_le_self hF.symm)
  have hFTop : MemLp FQ ∞ (volume.restrict Q) :=
    (memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall f.norm_coe_le_norm)).ae_eq hdata.symm
  have hRep := (killedResolventRep_spec hd hg j 0 hr nu.property lam.property.le FQ hFTop _).2 rfl
  rw [← hu, ZeroTraceSobolev.toL2_ofH10Function] at hRep
  have hcu := u.toH1Function.coeFn_toScalarL2
  have hL := Viscous.livePathLawFor_isViscousPathFamily hd hg j nu
  have hQ : ∀ᵐ x ∂volume.restrict Q, u.toH1Function x =
      energyform_pathLaplace (Viscous.livePathLawFor hd hg j nu) G lam f x := by
    filter_upwards [hRep.2, hcu, ae_restrict_mem G.isOpen.measurableSet] with x hx hx' hxQ
    rw [← hx', hx (subset_closure hxQ)]
    have he := Invariance.diss_killed_laplace hd hg j nu hL 0 hr lam f FQ hFTop hdata hxQ
    simpa only [energyform_pathLaplace, integral_Ici_eq_integral_Ioi] using he
  have hext := (ae_eq_restrict_iff_indicator_ae_eq G.isOpen.measurableSet).1 hQ
  have hw : ⇑w.toScalarL2 =ᵐ[volume] ⇑w := by
    simpa only [volumeMeasureOn, Measure.restrict_univ] using w.coeFn_toScalarL2
  exact hw.trans ((Filter.EventuallyEq.of_eq (energyform_zeroExtend_apply G.isOpen.measurableSet u)).trans hext)

/-- For compact continuous data the whole-space weak solution given by
cube exhaustion has the value class of the path Laplace transform. -/
theorem dissResolvent_exhaustion
    (f : Vec d →ᵇ ℝ) (F : ScalarL2 (Set.univ : Set (Vec d)))
    (hF : (⇑f) =ᵐ[volume] ⇑F)
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : Interfaces.Invariance.isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S) :
    ∃ v, isWholeSpaceWeakResolvent hg j nu lam F v ∧ v.1 = S.resolvent lam F := by
  let : NeZero d := ⟨by omega⟩
  let L := Viscous.livePathLawFor hd hg j nu
  have hL := Viscous.livePathLawFor_isViscousPathFamily hd hg j nu
  obtain ⟨K, hK⟩ := hL.1
  obtain ⟨u, v, hu, hconv, hv⟩ := dissResolvent_exhaustion_weak hg j nu lam hd lam.property F
  refine ⟨(v.toScalarL2, wholeGradientIso v.gradToHilbertVectorL2), hv, ?_⟩
  apply denseRange_energyform_testL2.eq_of_inner_left ℝ
  intro φ
  let Q (n : ℕ) := triadicCube d ⟨n + 1, Nat.succ_pos n⟩
  let w (n : ℕ) := energyform_zeroExtend (Q n).isOpen.measurableSet (u n)
  let A (n : ℕ) := (Q n : Set (Vec d)).indicator (energyform_pathLaplace L (Q n) lam f)
  have hw (n : ℕ) : ⇑(w n).toScalarL2 =ᵐ[volume] A n :=
    energyform_killed_zeroExtend_ae hd hg j nu lam (by positivity) f F hF (u n) (hu n)
  let T := (InnerProductSpace.toDual ℝ _ (energyform_testL2 φ)).comp
    (ContinuousLinearMap.fst ℝ (ScalarL2 (Set.univ : Set (Vec d))) (HilbertVectorL2 (Set.univ : Set (Vec d))))
  have hweak := hconv T
  have heq (n : ℕ) : T ((w n).toScalarL2, (w n).gradToHilbertVectorL2) = ∫ x, φ x * A n x := by
    change inner ℝ (energyform_testL2 φ) (w n).toScalarL2 = _
    rw [← real_inner_comm (energyform_testL2 φ) (w n).toScalarL2, energyform_testL2_pairing]
    apply integral_congr_ae
    filter_upwards [hw n] with x hx
    rw [hx, mul_comm]
  have hlim : Tendsto (fun n => ∫ x, φ x * A n x) atTop
      (𝓝 (∫ x, φ x * energyform_pathLaplace L ⊤ lam f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * ((lam : ℝ)⁻¹ * ‖f‖)) ?_
      ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mul_const _) ?_ ?_
    · intro n
      exact (φ.continuous.measurable.mul
        ((measurable_energyform_pathLaplace L hK.1 (Q n) lam f).indicator
          (Q n).isOpen.measurableSet)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases hx : x ∈ Q n
      · rw [show A n x = energyform_pathLaplace L (Q n) lam f x from indicator_of_mem hx _]
        exact norm_energyform_pathLaplace_le L (Q n) lam f x
      · rw [show A n x = 0 from indicator_of_notMem hx _, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr lam.property.le) (norm_nonneg _)
    · exact Eventually.of_forall fun x =>
        (tendsto_energyform_pathLaplace_triadic L hK.1 lam f x).const_mul _
  have hweak' : Tendsto (fun n => ∫ x, φ x * A n x) atTop
      (𝓝 (T (v.toScalarL2, v.gradToHilbertVectorL2))) := by
    refine hweak.congr heq
  calc
    inner ℝ v.toScalarL2 (energyform_testL2 φ) =
        T (v.toScalarL2, v.gradToHilbertVectorL2) := real_inner_comm _ _
    _ = _ := (tendsto_nhds_unique hweak' hlim).trans
      (energyform_resolvent_path_pairing L hK.1 S hS lam f F hF φ).symm

end SpontaneousStochasticity.Energyform
