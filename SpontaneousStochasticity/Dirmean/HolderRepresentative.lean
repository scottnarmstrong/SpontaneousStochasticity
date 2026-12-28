module

public import SpontaneousStochasticity.Viscous.Assembly.CubeRepresentative
public import SpontaneousStochasticity.Pairing.Basic
public import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationCarrier
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Measurability of the Hölder seminorm of local potential classes -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Filter Pairing DivergenceFormProcess.Form
open scoped ENNReal

/-- With zero divergence load, the normalized pair norm is just the
weighted potential seminorm. -/
theorem dirichlet_holderPairNorm_zero {d : ℕ} (m : ℤ) (β s : ℝ)
    (V : Set (Vec d)) (u : Vec d → ℝ) :
    holderPairNorm m β s V u 0 =
      ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * pairingHolderSeminormOn V (1 - β) u := by
  have he : pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ (0 : Vec d → Vec d)) = 0 := by
    simp only [pairingHolderSeminormOn, Function.comp_apply, Pi.zero_apply, sub_self, norm_zero,
      zero_div, ENNReal.ofReal_zero]
    change (⨆ x ∈ V, ⨆ y ∈ V, ⨆ _ : x ≠ y, (⊥ : ℝ≥0∞)) = ⊥
    simp only [iSup_bot]
  rw [holderPairNorm, he, mul_zero, add_zero]

private theorem dirichlet_holder_extension {d : ℕ} {V : Set (Vec d)} {f : Vec d → ℝ}
    {α : ℝ} (hα : 0 < α) (h : pairingHolderSeminormOn V α f < ⊤) :
    ∃ v : C(closure V, ℝ), ∀ x (hx : x ∈ V), v ⟨x, subset_closure hx⟩ = f x := by
  let L := (pairingHolderSeminormOn V α f).toReal
  let K := L * (d : ℝ) ^ α
  have hK : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdist (x y : Vec d) : euclideanDist x y ≤ (d : ℝ) * dist x y := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec, dist_eq_norm]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  have hbound {x y : Vec d} (hx : x ∈ V) (hy : y ∈ V) :
      dist (f x) (f y) ≤ K * dist x y ^ α := by
    by_cases he : x = y
    · rw [he, dist_self]
      positivity
    have hpos : 0 < euclideanDist x y ^ α := by
      apply Real.rpow_pos_of_pos _ _
      rw [euclideanDist_eq_norm_sub_ofVec]
      have h := (HilbertVec.continuousLinearEquivVec d).symm.injective
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun he' => he (h he')))
    have hxy : ENNReal.ofReal (‖f x - f y‖ / euclideanDist x y ^ α) ≤
        pairingHolderSeminormOn V α f :=
      le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le he le_rfl))))
    rw [← ENNReal.ofReal_toReal h.ne] at hxy
    have hle : ‖f x - f y‖ ≤ L * euclideanDist x y ^ α :=
      (div_le_iff₀ hpos).mp ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hxy)
    have hh := Real.rpow_le_rpow (euclideanDist_nonneg x y) (hdist x y) hα.le
    rw [Real.mul_rpow (Nat.cast_nonneg d) dist_nonneg] at hh
    rw [dist_eq_norm, show K = L * (d : ℝ) ^ α from rfl, mul_assoc]
    exact hle.trans (mul_le_mul_of_nonneg_left hh ENNReal.toReal_nonneg)
  have hH : HolderOnWith K.toNNReal α.toNNReal f V := by
    intro x hx y hy
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le, ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ dist x y from dist_nonneg) hα.le,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (hbound hx hy)
  have huc : UniformContinuous (fun x : V => f x) :=
    (hH.uniformContinuousOn (Real.toNNReal_pos.mpr hα)).restrict
  let i : V → closure V := Set.inclusion subset_closure
  have hi : IsUniformInducing i := (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hd : DenseRange i := (denseRange_inclusion_iff subset_closure).mpr (subset_refl _)
  let H := hi.isDenseInducing hd
  refine ⟨⟨H.extend (fun x : V => f x), (uniformContinuous_uniformly_extend hi hd huc).continuous⟩, ?_⟩
  intro x hx
  exact H.extend_eq huc.continuous ⟨x, hx⟩

/-- A finite potential seminorm supplies an H¹ representative continuous
on the closed cube, with the original gradient and the same seminorm. -/
theorem exists_dirichlet_continuous_representative {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpen V) (m : ℤ) {β s : ℝ} (hβ : β < 1)
    (w : H1Function V) {u : Vec d → ℝ} (hu : u =ᵐ[volumeMeasureOn V] w.toFun)
    (hN : holderPairNorm m β s V u 0 < ⊤) :
    ∃ v : H1Function V, v.grad = w.grad ∧ ContinuousOn v.toFun (closure V) ∧
      holderPairNorm m β s V v.toFun 0 = holderPairNorm m β s V u 0 := by
  classical
  have ht : pairingHolderSeminormOn V (1 - β) u < ⊤ := by
    by_contra! h
    rw [dirichlet_holderPairNorm_zero, top_le_iff.mp h,
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))] at hN
    exact (lt_irrefl _ hN)
  obtain ⟨f, hf⟩ := dirichlet_holder_extension (sub_pos.mpr hβ) ht
  let g (x : Vec d) : ℝ := if hx : x ∈ closure V then f ⟨x, hx⟩ else 0
  have hgu (x : Vec d) (hx : x ∈ V) : g x = u x := by
    dsimp only [g]
    rw [dite_eq_left (subset_closure hx), hf x hx]
  have hae : g =ᵐ[volumeMeasureOn V] w.toFun := by
    filter_upwards [hu, ae_restrict_mem (μ := volume) hV.measurableSet] with x hx hmem
    exact (hgu x hmem).trans hx
  let v : H1Function V := ⟨g, w.grad, (memLp_congr_ae hae).mpr w.memL2, w.gradMemL2, ?_⟩
  · refine ⟨v, rfl, ?_, ?_⟩
    · apply continuousOn_iff_continuous_domRestrict.mpr
      apply f.continuous.congr
      intro x
      change f x = g x
      dsimp only [g]
      rw [dite_eq_left x.2]
    · simp only [dirichlet_holderPairNorm_zero, pairingHolderSeminormOn]
      congr 1
      exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => by
        change (⨆ _ : x ≠ y, ENNReal.ofReal (‖g x - g y‖ / _)) = _
        rw [hgu x hx, hgu y hy]
  · intro i φ hφ hc hs
    calc
      _ = ∫ x in V, w.toFun x * fderiv ℝ φ x (basisVec i) :=
        integral_congr_ae (hae.mono fun x hx => by rw [hx])
      _ = _ := w.hasWeakGradient i φ hφ hc hs

private theorem dirichlet_viscous_inclusion {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpenBoundedConvexDomain V) [CompactSpace (closure V)] :
    MeasurableEmbedding (Viscous.viscousCubeRepToL2 hV) := by
  let : PolishSpace (closure V) := isClosed_closure.polishSpace
  let : PolishSpace C(closure V, ℝ) := inferInstance
  have hLip : LipschitzWith (scalarL2Factor V).toNNReal (Viscous.viscousCubeRepToL2 hV) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (scalarL2Factor_nonneg V)]
    apply norm_scalarL2_le_of_ae_bound hV _ (norm_nonneg _)
    filter_upwards [Lp.coeFn_sub (Viscous.viscousCubeRepToL2 hV v) (Viscous.viscousCubeRepToL2 hV w),
      Viscous.viscousCubeRepToL2_ae hV v, Viscous.viscousCubeRepToL2_ae hV w,
      ae_restrict_mem (μ := volume) hV.isOpen.measurableSet] with x hsub hv hw hx
    rw [hsub, Pi.sub_apply, hv hx, hw hx, ← Real.norm_eq_abs]
    exact (v - w).norm_coe_le_norm ⟨x, subset_closure hx⟩
  apply hLip.continuous.measurableEmbedding
  intro v w h
  have hae : Viscous.viscousCubeRepExtend v =ᵐ[volumeMeasureOn V] Viscous.viscousCubeRepExtend w := by
    filter_upwards [Viscous.viscousCubeRepToL2_ae hV v, Viscous.viscousCubeRepToL2_ae hV w,
      ae_restrict_mem (μ := volume) hV.isOpen.measurableSet] with x hv hw hx
    rw [Viscous.viscousCubeRepExtend, dite_eq_left hx, Viscous.viscousCubeRepExtend, dite_eq_left hx,
      ← hv hx, ← hw hx, h]
  have hc (v : C(closure V, ℝ)) : ContinuousOn (Viscous.viscousCubeRepExtend v) V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc' : Continuous (v ∘ Set.inclusion (subset_closure : V ⊆ closure V)) :=
      v.continuous.comp (continuous_inclusion _)
    exact hc'.congr (fun x => by
      change v ⟨x.1, subset_closure x.2⟩ = Viscous.viscousCubeRepExtend v x.1
      simp only [Viscous.viscousCubeRepExtend, dite_eq_left x.2])
  have he := Measure.eqOn_open_of_ae_eq hae hV.isOpen (hc v) (hc w)
  have hd := (denseRange_inclusion_iff subset_closure).2 (subset_refl (closure V))
  apply ContinuousMap.coe_injective
  apply hd.equalizer v.continuous w.continuous
  funext x
  have hh := he x.2
  simpa only [Viscous.viscousCubeRepExtend, dite_eq_left x.2, Function.comp_apply, Set.inclusion] using hh

private theorem dirichlet_holder_measurable_on_continuousMaps {d : ℕ} {V : Set (Vec d)}
    [CompactSpace (closure V)] (m : ℤ) (β s : ℝ) :
    Measurable (fun v : C(closure V, ℝ) => holderPairNorm m β s V (Viscous.viscousCubeRepExtend v) 0) := by
  simp only [dirichlet_holderPairNorm_zero, pairingHolderSeminormOn, ENNReal.mul_iSup]
  apply LowerSemicontinuous.measurable
  refine lowerSemicontinuous_biSup fun x hx => lowerSemicontinuous_biSup fun y hy =>
    lowerSemicontinuous_iSup fun _ => ?_
  have h (z : Vec d) (hz : z ∈ V) :
      Continuous (fun v : C(closure V, ℝ) => Viscous.viscousCubeRepExtend v z) := by
    simpa only [Viscous.viscousCubeRepExtend, dite_eq_left hz] using
      (continuous_eval_const (⟨z, subset_closure hz⟩ : closure V))
  exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    (ENNReal.continuous_ofReal.comp (((h x hx).sub (h y hy)).norm.div_const _))).lowerSemicontinuous

/-- A measurable scalar class that admits a finite Hölder representative
almost surely has a representative with measurable normalized Hölder norm. -/
theorem exists_dirichlet_holder_representative {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {V : Set (Vec d)} (hV : IsOpenBoundedConvexDomain V)
    (m : ℤ) {β s : ℝ} (hβ : β < 1)
    {p : Ω → ScalarL2 V} (hp : AEMeasurable p μ) {w : Ω → Vec d → ℝ} {M : Ω → ℝ≥0∞}
    (hpw : ∀ᵐ ω ∂μ, (p ω : Vec d → ℝ) =ᵐ[volumeMeasureOn V] w ω)
    (hw : ∀ᵐ ω ∂μ, ∃ u : Vec d → ℝ, u =ᵐ[volumeMeasureOn V] w ω ∧
      holderPairNorm m β s V u 0 ≤ M ω ∧ M ω < ⊤) :
    ∃ v : Ω → Vec d → ℝ, (∀ᵐ ω ∂μ, v ω =ᵐ[volumeMeasureOn V] w ω) ∧
      (∀ ω x, x ∉ V → v ω x = w ω x) ∧
      AEMeasurable (fun ω => holderPairNorm m β s V (v ω) 0) μ ∧
      ∀ᵐ ω ∂μ, holderPairNorm m β s V (v ω) 0 ≤ M ω := by
  classical
  let : CompactSpace (closure V) := isCompact_iff_compactSpace.mp
    hV.isBoundedDomain.isBounded.isCompact_closure
  obtain ⟨R, hR, hRi⟩ := (dirichlet_viscous_inclusion hV).exists_measurable_extend
    (g := (id : C(closure V, ℝ) → C(closure V, ℝ))) measurable_id
    (fun _ => ⟨0⟩)
  let v (ω : Ω) (x : Vec d) := if x ∈ V then Viscous.viscousCubeRepExtend (R (p ω)) x else w ω x
  have hnorm (ω : Ω) : holderPairNorm m β s V (v ω) 0 =
      holderPairNorm m β s V (Viscous.viscousCubeRepExtend (R (p ω))) 0 := by
    simp only [dirichlet_holderPairNorm_zero, pairingHolderSeminormOn]
    congr 1
    refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
    simp only [v, ite_eq_left hx, ite_eq_left hy]
  have hae : ∀ᵐ ω ∂μ, (v ω =ᵐ[volumeMeasureOn V] w ω) ∧
      holderPairNorm m β s V (v ω) 0 ≤ M ω := by
    filter_upwards [hpw, hw] with ω hω hwu
    obtain ⟨u, hu, hbound, hfin⟩ := hwu
    have htop : pairingHolderSeminormOn V (1 - β) u < ⊤ := by
      by_contra! h
      have h' := (hbound.trans_lt hfin).ne
      rw [dirichlet_holderPairNorm_zero, top_le_iff.mp h,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))] at h'
      exact h' rfl
    obtain ⟨f, hf⟩ := dirichlet_holder_extension (sub_pos.mpr hβ) htop
    have hclass : Viscous.viscousCubeRepToL2 hV f = p ω := by
      apply Lp.ext
      filter_upwards [Viscous.viscousCubeRepToL2_ae hV f, hω, hu,
        ae_restrict_mem (μ := volume) hV.isOpen.measurableSet] with x hv hp' hu' hx
      rw [hv hx, hf x hx, hu', hp']
    have hrep : R (p ω) = f := hclass ▸ congrFun hRi f
    have hpoint (x) (hx : x ∈ V) : v ω x = u x := by
      simp only [v, ite_eq_left hx, hrep, Viscous.viscousCubeRepExtend, dite_eq_left hx, hf x hx]
    refine ⟨?_, ?_⟩
    · filter_upwards [hu, ae_restrict_mem (μ := volume) hV.isOpen.measurableSet] with x hh hx
      rw [hpoint x hx, hh]
    · have hnorm' : holderPairNorm m β s V (v ω) 0 = holderPairNorm m β s V u 0 := by
        simp only [dirichlet_holderPairNorm_zero, pairingHolderSeminormOn]
        congr 1
        exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => by
          rw [hpoint x hx, hpoint y hy]
      exact hnorm' ▸ hbound
  refine ⟨v, hae.mono fun _ h => h.1, fun _ _ hx => ite_eq_right hx, ?_, hae.mono fun _ h => h.2⟩
  simp_rw [hnorm]
  exact (dirichlet_holder_measurable_on_continuousMaps m β s).comp_aemeasurable (hR.comp_aemeasurable hp)

end SpontaneousStochasticity.Dirmean
