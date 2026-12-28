module

public import SpontaneousStochasticity.Interfaces.Energyform
import SpontaneousStochasticity.Energyform.TestApproximation
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Extension of local weak identities to compact Sobolev tests -/

public section

namespace SpontaneousStochasticity.Energyform

open Homogenization Interfaces.Energyform MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

private theorem integral_mul_tendsto_of_eLpNorm {μ : Measure (Vec d)}
    {f : ℕ → Vec d → ℝ} {a b : Vec d → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hf : ∀ n, MemLp (f n) 2 μ)
    (ht : Tendsto (fun n => eLpNorm (fun x => f n x - b x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * f n x ∂μ) atTop (𝓝 (∫ x, a x * b x ∂μ)) := by
  have hL : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hb.toLp b)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf b hb).2 ht
  have heq (g : Vec d → ℝ) (hg : MemLp g 2 μ) :
      inner ℝ (ha.toLp a) (hg.toLp g) = ∫ x, a x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, real_inner_comm]
    rfl
  have h := (continuous_const.inner continuous_id : Continuous (fun z : Lp ℝ 2 μ =>
    inner ℝ (ha.toLp a) z)).tendsto (hb.toLp b) |>.comp hL
  simpa only [Function.comp_def, heq] using h

private theorem continuous_memLp_top_compact {f : Vec d → ℝ} (hf : Continuous f)
    {K : Set (Vec d)} (hK : IsCompact K) : MemLp f ∞ (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC (mem_image_of_mem _ hx))

private theorem compact_smooth_grad_memLp (G : Opens (Vec d)) (φ : 𝓓(G, ℝ))
    (i : Fin d) (K : Set (Vec d)) :
    MemLp (fun x => fderiv ℝ (⇑φ) x (basisVec i)) 2 (volume.restrict K) :=
  (((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict K

/-- Smooth compact tests determine the same weak equation for compactly
supported Sobolev tests. Only local square integrability of the load and flux
is needed. -/
theorem energyform_weak_test_extension (G : Opens (Vec d)) (g : Vec d → ℝ)
    (F : Vec d → Vec d)
    (hloc : ∀ K : Set (Vec d), IsCompact K → K ⊆ (G : Set (Vec d)) →
      MemL2On K g ∧ GradMemL2On K F)
    (hweak : ∀ φ : 𝓓(G, ℝ),
      (∫ x in (G : Set (Vec d)), g x * φ x) =
        ∫ x in (G : Set (Vec d)), vecDot (F x) (fun i => fderiv ℝ (⇑φ) x (basisVec i)))
    (v : H1Function (G : Set (Vec d))) (hv : HasCompactSupport (⇑v))
    (hvG : tsupport (⇑v) ⊆ (G : Set (Vec d))) :
    (∫ x in (G : Set (Vec d)), g x * v x) =
      ∫ x in (G : Set (Vec d)), vecDot (F x) (v.grad x) := by
  obtain ⟨K, φ, hK, hKG, hvK, hφK, hvg, hval, hgrad⟩ :=
    exists_energyform_supported_test_approx G v hv hvG
  obtain ⟨hg, hF⟩ := hloc K hK hKG
  let D (n : ℕ) (x : Vec d) (i : Fin d) := fderiv ℝ (⇑(φ n)) x (basisVec i)
  have hL := integral_mul_tendsto_of_eLpNorm hg
    (v.memL2.mono_measure (Measure.restrict_mono hKG le_rfl))
    (fun n => ((φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport).restrict K)
    hval
  have hR (i : Fin d) := integral_mul_tendsto_of_eLpNorm (hF i)
    ((v.gradMemL2 i).mono_measure (Measure.restrict_mono hKG le_rfl))
    (fun n => compact_smooth_grad_memLp G (φ n) i K) (hgrad i)
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hR i)
  have hsum (w : Vec d → Vec d) (hw : GradMemL2On K w) :
      ∫ x in K, vecDot (F x) (w x) = ∑ i : Fin d, ∫ x in K, F x i * w x i := by
    unfold vecDot
    exact integral_finsetSum _ (fun i _ => (hF i).integrable_mul (hw i))
  have hgradφ (n : ℕ) : GradMemL2On K (D n) := fun i =>
    compact_smooth_grad_memLp G (φ n) i K
  have hgradv : GradMemL2On K v.grad := fun i =>
    (v.gradMemL2 i).mono_measure (Measure.restrict_mono hKG le_rfl)
  have hR' : Tendsto (fun n => ∫ x in K, vecDot (F x) (D n x)) atTop
      (𝓝 (∫ x in K, vecDot (F x) (v.grad x))) := by
    simp_rw [hsum _ hgradv, hsum _ (hgradφ _)]
    exact ht
  have hrestrictL {w : Vec d → ℝ} (hw : tsupport w ⊆ K) :
      ∫ x in (G : Set (Vec d)), g x * w x = ∫ x in K, g x * w x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero G.isOpen.measurableSet hKG
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hw h)), mul_zero])
  have hrestrictR {w : Vec d → Vec d}
      (hw : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), x ∉ K → w x = 0) :
      ∫ x in (G : Set (Vec d)), vecDot (F x) (w x) = ∫ x in K, vecDot (F x) (w x) := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero G.isOpen.measurableSet.nullMeasurableSet hKG
    have hzero : ∀ᵐ x ∂volume.restrict ((G : Set (Vec d)) \ K),
        vecDot (F x) (w x) = 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hw,
        ae_restrict_mem (G.isOpen.measurableSet.diff hK.measurableSet)] with x hx hx'
      rw [hx hx'.2, vecDot_zero_right]
    exact ae_imp_of_ae_restrict hzero
  have hφ0 (n : ℕ) : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), x ∉ K → D n x = 0 :=
    Eventually.of_forall fun x hx => by
      have hz := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hφK n h))
      funext i
      simp only [D, hz, zero_apply, Pi.zero_apply]
  have hweakK (n : ℕ) :
      (∫ x in K, g x * φ n x) = ∫ x in K, vecDot (F x) (D n x) := by
    rw [← hrestrictL (hφK n), ← hrestrictR (hφ0 n)]
    exact hweak (φ n)
  rw [hrestrictL hvK, hrestrictR hvg]
  apply tendsto_nhds_unique hL
  exact (tendsto_congr hweakK).2 hR'

/-- The extension from compact smooth tests to compact Sobolev tests. -/
theorem dissTestExtensionStmt_cond : dissTestExtensionStmt := by
  intro d hd G gamma hg j nu u g Du _hDu hloc a Fweak v hv hvG
  refine energyform_weak_test_extension G g (fun x => matVecMul (a x) (Du x))
    ?_ Fweak v hv hvG
  intro K hK hKG
  obtain ⟨_, hgK, hDuK⟩ := hloc K hK hKG
  refine ⟨hgK, fun i => ?_⟩
  have hac : Continuous a := continuous_const.add (Viscous.anchoredStream_continuous hg j)
  change MemLp (fun x => ∑ k : Fin d, a x i k * Du x k) 2 (volume.restrict K)
  apply memLp_finsetSum
  intro k _
  have hak := (continuous_apply k).comp ((continuous_apply i).comp hac)
  exact (continuous_memLp_top_compact hak hK).fun_mul (hDuK k)

end SpontaneousStochasticity.Energyform
