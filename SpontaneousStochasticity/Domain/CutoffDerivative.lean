module

public import SpontaneousStochasticity.Domain.CutoffL2
public import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.ZeroExtension
import Homogenization.Sobolev.H1.Algebra.Membership
import Homogenization.Sobolev.MatchedPair.Core

/-! # The distributional product rule for a supported cutoff -/

public section

namespace SpontaneousStochasticity.Domain

open CurrentOperatorLimit Filter Function Homogenization LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions SchwartzMap

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- The weak product rule after localization, in the Euclidean Fourier
carrier. Both the cutoff and its derivatives vanish outside the cube used
to represent the weak gradient. -/
theorem domain_cutoff_derivative {G W : Set (Vec d)}
    (hW : IsOpenBoundedConvexDomain W) (hWG : W ⊆ G)
    (ζ : 𝓓((⊤ : Opens (Vec d)), ℝ)) (hζW : tsupport (⇑ζ) ⊆ W)
    (w : H1Function G) (v : ScalarL2 G) (hw : w.toScalarL2 = v)
    (U : L²) (hU : ∀ᵐ x ∂(volume : Measure E),
      U x = Complex.ofReal (ζ (WithLp.ofLp x) * v (WithLp.ofLp x)))
    (i : Fin d) (g₁ g₂ : L²)
    (h₁ : ∀ᵐ x ∂(volume : Measure E), g₁ x = Complex.ofReal
      (ζ (WithLp.ofLp x) * W.indicator (fun y => w.grad y i) (WithLp.ofLp x)))
    (h₂ : ∀ᵐ x ∂(volume : Measure E), g₂ x = Complex.ofReal
      (fderiv ℝ (⇑ζ) (WithLp.ofLp x) (basisVec i) * v (WithLp.ofLp x))) :
    lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistribution U) =
      Lp.toTemperedDistribution (g₁ + g₂) := by
  let V := w.restrict hW.isOpen hWG
  let z := V.mulContDiffHasCompactSupport ζ.contDiff ζ.hasCompactSupport
  obtain ⟨y, hy⟩ := memH10_mul_of_contDiff_hasCompactSupport hW
    ζ.contDiff ζ.hasCompactSupport hζW V.memH1
  have ht : y.toH1Function.toFun = z.toFun := hy
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have hμ : volume.restrict W ≤ volume.restrict G := Measure.restrict_mono hWG le_rfl
  have hwv : (⇑v : Vec d → ℝ) =ᵐ[volume.restrict W] w.toFun := by
    rw [← hw]
    exact w.coeFn_toScalarL2.filter_mono (ae_mono hμ)
  have hyv : (⇑y.toH1Function.toScalarL2 : Vec d → ℝ) =ᵐ[volume.restrict W]
      fun x => ζ x * v x := by
    filter_upwards [y.toH1Function.coeFn_toScalarL2, hwv] with x hx hx'
    rw [hx, hy, hx']
    rfl
  have hvalues : oplimitZeroExtendL2 hW.isOpen.measurableSet y.toH1Function.toScalarL2 = U := by
    apply Lp.ext
    have H := he.quasiMeasurePreserving.ae_eq_comp
      ((ae_eq_restrict_iff_indicator_ae_eq hW.isOpen.measurableSet).mp hyv)
    filter_upwards [H, hU, oplimitZeroExtendL2_ae hW.isOpen.measurableSet y.toH1Function.toScalarL2]
      with x hx hu hp
    rw [hp, hu]
    change Complex.ofReal (W.indicator (⇑y.toH1Function.toScalarL2) (e x)) =
      Complex.ofReal (ζ (e x) * v (e x))
    dsimp only [Function.comp_apply] at hx
    rw [hx]
    congr 1
    by_cases h : e x ∈ W
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, image_eq_zero_of_notMem_tsupport (fun hz => h (hζW hz)), zero_mul]
  have hgradeq : (fun x => y.toH1Function.grad x i) =ᵐ[volume.restrict W]
      fun x => ζ x * w.grad x i + fderiv ℝ (⇑ζ) x (basisVec i) * v x := by
    filter_upwards [gradCoord_ae_eq_of_toFun_eq hW.isOpen y.toH1Function z ht i, hwv]
      with x hx hx'
    rw [hx]
    rw [H1Function.mulContDiffHasCompactSupport_grad]
    change ζ x * w.grad x i + w x * fderiv ℝ (⇑ζ) x (basisVec i) = _
    rw [hx', mul_comm (w x)]
  have hsum : ∀ᵐ x ∂(volume : Measure E), (g₁ + g₂) x =
      Complex.ofReal (W.indicator (fun z => y.toH1Function.grad z i) (WithLp.ofLp x)) := by
    have H := he.quasiMeasurePreserving.ae_eq_comp
      ((ae_eq_restrict_iff_indicator_ae_eq hW.isOpen.measurableSet).mp hgradeq)
    filter_upwards [H, h₁, h₂, Lp.coeFn_add g₁ g₂] with x hx hx₁ hx₂ hadd
    rw [hadd, Pi.add_apply, hx₁, hx₂, ← Complex.ofReal_add]
    change Complex.ofReal
        (ζ (e x) * W.indicator (fun y => w.grad y i) (e x) +
          fderiv ℝ (⇑ζ) (e x) (basisVec i) * v (e x)) =
      Complex.ofReal (W.indicator (fun z => y.toH1Function.grad z i) (e x))
    dsimp only [Function.comp_apply] at hx
    rw [hx]
    congr 1
    by_cases h : e x ∈ W
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · have hzero : fderiv ℝ (⇑ζ) (e x) = 0 :=
        notMem_support.mp (fun hb => h (hζW (support_fderiv_subset ℝ hb)))
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, hzero,
        zero_apply, zero_mul, mul_zero, add_zero]
  have H := domain_dirichlet_fourier_derivative hW.isOpen.measurableSet
    hW.isBoundedDomain.isBounded y i (g₁ + g₂) hsum
  rw [hvalues, EuclideanSpace.basisFun_apply] at H
  exact H

end SpontaneousStochasticity.Domain
