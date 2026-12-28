module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.PathResults.Pairing.Cancellation
import SpontaneousStochasticity.PathResults.Pairing.Estimate
import SpontaneousStochasticity.PathResults.Pairing.Forward
import SpontaneousStochasticity.PathResults.Pairing.Heat
import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Viscous.Exist.Representative

/-! # Comparison of the killed diffusion and Dirichlet heat semigroups -/

public section

namespace SpontaneousStochasticity.PathResults.Pairing

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ} {z : Vec d} {r a h : ℝ}
  {f g : Wave d} {G R : Wave d → Wave d}

private theorem bilinear (heat : dirichletHeatStmt) (pointwise : pointwiseComparisonStmt)
    {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : Ioi (0 : ℝ)) (hr : 0 < r) (ha : 0 < a) (hh : 0 < h)
    (hf : smoothTest (openCube z r) f) (ht : smoothTest (openCube z r) g)
    (C : Control (openCube z r) G) (K : Control (openCube z r) R)
    (hR : greenDifference (openCube z r) ν a (anchoredStream hg (Gauge.negateOmegaReg j)) R)
    (hc : comparisonAtTime z r a h (livePathLawFor hd hg j ν) G f) :
    bilinearEstimate z r a h (livePathLawFor hd hg j ν) G R f g := by
  unfold bilinearEstimate
  intro Q H D B normQ
  let L := livePathLawFor hd hg j ν
  let U := H g
  let V := fun t => lap (U t)
  let F := fun t => lap (H f t)
  let Y := fun t => lap (F t)
  let W := fun t => G (F t)
  let Z := fun t => G (Y t)
  let P := fun s => ∫ x in Q, g x * killedAt Q L s (Z (h-s)) x
  let J := fun s => ∫ x in Q, U s x * Z (h-s) x
  obtain ⟨hu, _, du⟩ := heat_trace heat hd hr ha ht h 0
  have hv : Trace Q h V := (heat_trace heat hd hr ha ht h 1).1
  obtain ⟨hF, h₁, df⟩ := heat_trace heat hd hr ha hf h 1
  obtain ⟨hY, h₂, _⟩ := heat_trace heat hd hr ha hf h 2
  have hw : ContinuousOn (Function.uncurry W) (Icc 0 h ×ˢ univ) := hF.green_cont C
  have hz : ContinuousOn (Function.uncurry Z) (Icc 0 h ×ˢ univ) := hY.green_cont C
  have dw : ∀ s ∈ Ioo 0 h, ∀ x, HasDerivAt (fun t => W t x) ((a : ℂ) * Z s x) s :=
    hF.green_deriv hY C df
  obtain ⟨iD, iP, eD⟩ := forward hd hg j ν hr hh ht C hc
    (initial_green heat hd hr ha hf C) hF.spatial hz
  obtain ⟨iB, iB', iJ, eB⟩ := cancel (U := U) (V := V) (W := W) (Z := Z)
    hh hu hv hw hz du dw
  have hinit : (∫ x in Q, U 0 x * W h x) = ∫ x in Q, g x * W h x := by
    apply setIntegral_congr_fun (viscousCube_domain z r).1.measurableSet
    intro x hx
    exact congrArg (· * W h x) ((heat d hd z r a hr ha g ht).1 (subset_closure hx))
  rw [hinit] at eB
  refine ⟨iD, iB, iB', ?_⟩
  have cmp (s) (hs : s ∈ Ioc 0 h) := pointwise d hd γ hg (Gauge.negateOmegaReg j)
    ν z r a hr ha R hR s hs.1 g ht
  apply combine (P := P) (J := J) (k := factor z r a h G R g)
    (b := normQ (lap f)) (c := normQ (lap (lap f))) ha hh iP iJ eD eB
  · have hs : h ∈ Ioc 0 h := ⟨hh, le_rfl⟩
    have h0 := left_mem_Icc.mpr hh.le
    exact compare_pair hd hg j ν hr ha hs C K ht (hu.spatial h (Ioc_subset_Icc_self hs))
      (cmp h hs) (hF.spatial 0 h0) (supQ_nonneg Q (lap f)) (h₁ 0 h0)
  · intro s hs
    have ht' := back_mem (Ioc_subset_Icc_self hs)
    exact compare_pair hd hg j ν hr ha hs C K ht (hu.spatial s (Ioc_subset_Icc_self hs))
      (cmp s hs) (hY.spatial _ ht') (supQ_nonneg Q (lap (lap f))) (h₂ _ ht')

/-- Lemma 9.1. The killed transition admits the pointwise Green formula,
its supremum bound, and the bilinear estimate with the product of the
two opposite-sign Green norms. -/
theorem semigroupComparison (op : greenOperatorStmt) (heat : dirichletHeatStmt)
    (pointwise : pointwiseComparisonStmt) : semigroupComparisonStmt := by
  intro d hd γ hg j ν z r a hr ha Q L k
  obtain ⟨G, hG, C⟩ := chooseGreen op hd hg j ν z hr ha
  obtain ⟨R, hR, K⟩ := chooseGreen op hd hg (Gauge.negateOmegaReg j) ν z hr ha
  have hk : anchoredStream hg (Gauge.negateOmegaReg j) = -k :=
    funext (Gauge.anchoredStream_negate_omegaReg hg j)
  refine ⟨G, R, hG, by rw [← hk]; exact hR, C.finite, K.finite, ?_⟩
  intro h hh f hf
  have hc := pointwise d hd γ hg j ν z r a hr ha G hG h hh f hf
  exact ⟨hc, fun g ht => bilinear heat pointwise hd hg j ν hr ha hh hf ht C K hR hc⟩

end

end SpontaneousStochasticity.PathResults.Pairing

namespace SpontaneousStochasticity.PathResults

export Pairing (semigroupComparison)

end SpontaneousStochasticity.PathResults
