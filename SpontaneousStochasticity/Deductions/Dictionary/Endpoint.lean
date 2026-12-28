module

import Homogenization.CoarseGraining.ThetaEllipticity
import Homogenization.Sobolev.H1.BasicLemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.FourierHarm.FourierGradient
import SpontaneousStochasticity.Yaglom.SmoothBalance.Pairing
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
import SpontaneousStochasticity.Yaglom.SmoothScalar.Variational
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density

/-! # The whole-space first-order Sobolev bound for the angular identity -/

namespace SpontaneousStochasticity.Deductions.Dictionary
open Yaglom

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal Laplacian LineDeriv SchwartzMap Topology

noncomputable section

variable {d : ℕ}

private abbrev GradientL2 (d : ℕ) := Lp (EVec d) 2 (volume : Measure (Vec d))
public abbrev ComplexL2 (d : ℕ) := Lp ℂ 2 (volume : Measure (EVec d))

@[expose] public def testPartial (f : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  fderiv ℝ f x (basisVec i)

private theorem pair_value (u : WholeL2 d) (v : H1Pair d) {ψ : Vec d → ℝ}
    (hv : (⇑v.1) =ᵐ[volume] ψ) :
    inner ℝ u v.1 = ∫ x, u x * ψ x := by
  rw [smoothScalar_scalar_inner]
  exact integral_congr_ae (hv.mono fun x hx => congrArg (u x * ·) hx)

private theorem pair_gradient (G : GradientL2 d) (v : H1Pair d) {ψ : Vec d → ℝ}
    (hv : (fun x => WithLp.ofLp (v.2 x)) =ᵐ[volume] fun x i => testPartial ψ i x) :
    inner ℝ G v.2 = ∫ x, vecDot (WithLp.ofLp (G x)) (fun i => testPartial ψ i x) := by
  rw [L2.inner_def]
  exact integral_congr_ae (hv.mono fun x hx =>
    (smoothScalar_inner_eq_vecDot (G x) (v.2 x)).trans
      (congrArg (vecDot (WithLp.ofLp (G x))) hx))

public theorem exists_smooth_test_pair {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (h0 : MemLp ψ 2 volume)
    (h1 : ∀ i, MemLp (testPartial ψ i) 2 volume) :
    ∃ v : H1Pair d,
      HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (v.2 x)) ∧
      (⇑v.1) =ᵐ[volume] ψ ∧
      (fun x => WithLp.ofLp (v.2 x)) =ᵐ[volume] fun x i => testPartial ψ i x := by
  let u : H1Function (Set.univ : Set (Vec d)) :=
    { toFun := ψ
      grad := fun x i => testPartial ψ i x
      memL2 := h0.restrict _
      gradMemL2 := fun i => (h1 i).restrict _
      hasWeakGradient := HasWeakGradientOn.of_contDiff (hψ.of_le (by simp)) }
  let v : H1Pair d := (u.toScalarL2, Energyform.wholeGradientIso u.gradToHilbertVectorL2)
  refine ⟨v, (Energyform.wholeWeakGradient_iff_graph _).2
    (h1_pair_mem_h1GraphClosedSubmodule u), ?_, ?_⟩
  · simpa only [Measure.restrict_univ] using u.coeFn_toScalarL2
  · have hg : (⇑(Energyform.wholeGradientIso u.gradToHilbertVectorL2)) =ᵐ[volume]
        (⇑u.gradToHilbertVectorL2) := Energyform.wholeGradientIso_ae _
    have hu : (⇑u.gradToHilbertVectorL2) =ᵐ[volume] hilbertifyVecField u.grad := by
      simpa only [Measure.restrict_univ] using u.coeFn_gradToHilbertVectorL2
    exact (hg.trans hu).mono fun _ hx => congrArg WithLp.ofLp hx

private theorem extend_weak_identity (u : WholeL2 d) (G : GradientL2 d)
    (h : ∀ φ : 𝓓((⊤ : Opens (Vec d)), ℝ), (∫ x, u x * φ x) =
      -(∫ x, vecDot (WithLp.ofLp (G x)) (fun i => testPartial (⇑φ) i x)))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (h0 : MemLp ψ 2 volume)
    (h1 : ∀ i, MemLp (testPartial ψ i) 2 volume) :
    (∫ x, u x * ψ x) = -(∫ x, vecDot (WithLp.ofLp (G x)) (fun i => testPartial ψ i x)) := by
  obtain ⟨v, hv, hval, hgrad⟩ := exists_smooth_test_pair hψ h0 h1
  obtain ⟨φ, seq, hlim, hae⟩ := exists_smooth_h1Pair_tendsto v hv
  have he (n : ℕ) : inner ℝ u (seq n).1 = -inner ℝ G (seq n).2 := by
    rw [pair_value u _ (hae n).1, pair_gradient G _ (hae n).2]
    exact h (φ n)
  have hc : Continuous (fun q : H1Pair d => inner ℝ u q.1) :=
    continuous_const.inner continuous_fst
  have hg : Continuous (fun q : H1Pair d => -inner ℝ G q.2) :=
    (continuous_const.inner continuous_snd).neg
  rw [← pair_value u v hval, ← pair_gradient G v hgrad]
  exact tendsto_nhds_unique ((hc.tendsto v).comp hlim)
    (((hg.tendsto v).comp hlim).congr fun n => (he n).symm)

private theorem extend_weak_partial (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (i : Fin d) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (h0 : MemLp ψ 2 volume) (h1 : ∀ j, MemLp (testPartial ψ j) 2 volume) :
    (∫ x, WithLp.ofLp (w.2 x) i * ψ x) = -(∫ x, w.1 x * testPartial ψ i x) := by
  let P : EVec d →L[ℝ] ℝ := EuclideanSpace.proj i
  let J : ℝ →L[ℝ] EVec d := ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (basisVec i))
  let hp : MemLp (fun x => WithLp.ofLp (w.2 x) i) 2 (volume.restrict Set.univ) :=
    (P.comp_memLp' (Lp.memLp w.2)).restrict Set.univ
  let u : WholeL2 d := hp.toLp (fun x => WithLp.ofLp (w.2 x) i)
  let hm : MemLp (⇑w.1) 2 volume := by simpa only [Measure.restrict_univ] using Lp.memLp w.1
  let G : GradientL2 d := J.compLp (hm.toLp (⇑w.1))
  have hu : (⇑u) =ᵐ[volume] fun x => WithLp.ofLp (w.2 x) i := by
    simpa only [Measure.restrict_univ] using hp.coeFn_toLp
  have hG : (fun x => WithLp.ofLp (G x)) =ᵐ[volume] fun x => w.1 x • basisVec i := by
    filter_upwards [J.coeFn_compLp (hm.toLp (⇑w.1)), hm.coeFn_toLp] with x hx hy
    rw [hx, hy]
    rfl
  have hval (f : Vec d → ℝ) : (∫ x, u x * f x) = ∫ x, WithLp.ofLp (w.2 x) i * f x :=
    integral_congr_ae (hu.mono fun x hx => congrArg (· * f x) hx)
  have hgrad (f : Vec d → ℝ) :
      (∫ x, vecDot (WithLp.ofLp (G x)) (fun j => testPartial f j x)) =
        ∫ x, w.1 x * testPartial f i x := by
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    rw [show WithLp.ofLp (G x) = w.1 x • basisVec i from hx, vecDot_smul_left, vecDot_basisVec_left]
  rw [← hval ψ, ← hgrad ψ]
  apply extend_weak_identity u G _ hψ h0 h1
  intro φ
  rw [hval, hgrad]
  have he := hw i (⇑φ) φ.contDiff φ.hasCompactSupport (Set.subset_univ _)
  rw [setIntegral_univ, setIntegral_univ] at he
  change (∫ x, w.1 x * testPartial (⇑φ) i x) = -(∫ x, WithLp.ofLp (w.2 x) i * φ x) at he
  rw [he, neg_neg]

private def euclideanCoordinates (d : ℕ) : Vec d ≃L[ℝ] EVec d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

private abbrev euclideanBasis (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

private theorem euclideanCoordinates_basis (i : Fin d) :
    euclideanCoordinates d (basisVec i) = euclideanBasis d i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

private def pullback (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(EVec d, ℂ)) : Vec d → ℝ :=
  L ∘ (⇑φ ∘ euclideanCoordinates d)

private theorem pullback_smooth (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(EVec d, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (pullback L φ) :=
  L.contDiff.comp (φ.smooth'.comp (euclideanCoordinates d).contDiff)

private theorem pullback_memLp (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(EVec d, ℂ)) :
    MemLp (pullback L φ) 2 volume :=
  L.comp_memLp' ((φ.memLp 2 volume).comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d)))

private theorem partial_pullback (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(EVec d, ℂ)) (i : Fin d) :
    testPartial (pullback L φ) i = pullback L (∂_{euclideanBasis d i} φ) := by
  funext x
  let e := euclideanCoordinates d
  have he := (L.hasFDerivAt.comp x
    ((φ.smooth'.differentiable (by simp) (e x)).hasFDerivAt.comp x e.hasFDerivAt)).fderiv
  change fderiv ℝ (L ∘ (φ.toFun ∘ e)) x (basisVec i) = _
  rw [he]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e,
    euclideanCoordinates_basis]
  rfl

private theorem pullback_partial_memLp (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(EVec d, ℂ)) (i : Fin d) :
    MemLp (testPartial (pullback L φ) i) 2 volume := by
  rw [partial_pullback]
  exact pullback_memLp _ _

public theorem exists_complexL2 (u : WholeL2 d) :
    ∃ U : ComplexL2 d, ∀ᵐ x ∂(volume : Measure (EVec d)),
      U x = Complex.ofReal (u (WithLp.ofLp x)) := by
  have hm : MemLp (⇑u) 2 volume := by simpa only [Measure.restrict_univ] using Lp.memLp u
  let h : MemLp (fun x : EVec d => Complex.ofReal (u (WithLp.ofLp x))) 2 volume :=
    (hm.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d))).ofReal
  exact ⟨h.toLp _, h.coeFn_toLp⟩

private theorem complex_pairing {u : WholeL2 d} {U : ComplexL2 d}
    (hu : ∀ᵐ x ∂(volume : Measure (EVec d)), U x = Complex.ofReal (u (WithLp.ofLp x)))
    (L : ℂ →L[ℝ] ℝ) (φ : 𝓢(EVec d, ℂ)) :
    L ((Lp.toTemperedDistribution U) φ) = ∫ x, u x * pullback L φ x := by
  have hi : Integrable (fun x : EVec d => φ x • U x) :=
    (φ.memLp 2 volume).integrable_mul (Lp.memLp U)
  rw [Lp.toTemperedDistribution_apply, ← L.integral_comp_comm hi]
  let e := MeasurableEquiv.toLp 2 (Vec d)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  rw [← he.integral_comp' (fun x : EVec d => L (φ x • U x))]
  apply integral_congr_ae
  filter_upwards [he.quasiMeasurePreserving.ae_eq_comp hu] with x hx
  change U (e x) = Complex.ofReal (u x) at hx
  change L (φ (e x) • U (e x)) = u x * L (φ (e x))
  rw [hx, smul_eq_mul, mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul]

/-- Whole-space H¹ data have an order-one Bessel representative for Lemma 12.6. -/
public theorem endpoint (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) :
    ∃ N, HasSobolevNormLE 1 (⇑w.1) N := by
  obtain ⟨U, hU⟩ := exists_complexL2 w.1
  have der (i : Fin d) : ∃ V : ComplexL2 d,
      besselPotential (EVec d) ℂ ((1 : ℝ) - 1)
        (∂_{euclideanBasis d i} (Lp.toTemperedDistribution U)) = Lp.toTemperedDistribution V := by
    let P : EVec d →L[ℝ] ℝ := EuclideanSpace.proj i
    have hm := (P.comp_memLp' (Lp.memLp w.2)).restrict Set.univ
    let u : WholeL2 d := hm.toLp (fun x => WithLp.ofLp (w.2 x) i)
    obtain ⟨V, hV⟩ := exists_complexL2 u
    refine ⟨V, ?_⟩
    rw [sub_self, besselPotential_zero, ContinuousLinearMap.id_apply]
    ext φ
    rw [lineDerivOp_apply_apply, map_neg]
    have he (L : ℂ →L[ℝ] ℝ) :
        L (-(Lp.toTemperedDistribution U (∂_{euclideanBasis d i} φ))) =
          L (Lp.toTemperedDistribution V φ) := by
      rw [map_neg, complex_pairing hU, complex_pairing hV, ← partial_pullback,
        ← extend_weak_partial w hw i (pullback_smooth L φ) (pullback_memLp L φ)
          (pullback_partial_memLp L φ)]
      apply integral_congr_ae
      have hu : ⇑u =ᵐ[volume] fun x => WithLp.ofLp (w.2 x) i := by
        have heq : ⇑u =ᵐ[volume.restrict Set.univ] fun x => WithLp.ofLp (w.2 x) i := hm.coeFn_toLp
        exact ((ae_restrict_iff' MeasurableSet.univ).mp heq).mono fun _ hx => hx trivial
      filter_upwards [hu] with x hx
      rw [hx]
    exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)
  choose V hV using der
  obtain ⟨W, hW, hN⟩ := FourierHarm.fourier_bessel_norm_le_of_gradient
    (euclideanBasis d) 1 U V hV
  exact ⟨_, U, W, hU, hW, hN⟩

end

end SpontaneousStochasticity.Deductions.Dictionary
