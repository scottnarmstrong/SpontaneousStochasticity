module

public import SpontaneousStochasticity.Deductions.Approximation.Upgrade
import all SpontaneousStochasticity.PathResults.Interfaces.CubeEstimates
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import all SpontaneousStochasticity.Holdercut.Coefficients
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier

/-! # Comparison on a fixed cube with varying skew field and viscosity -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

open DivergenceFormProcess.Form Pairing Resolvent ZeroTraceSobolev UniformRates Holdercut
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped Matrix.Norms.Elementwise Distributions

variable {Q : Set (Vec d)} {ν b : ℝ} {k : CoeffField d} {f v : Vec d → ℝ}

theorem continuous_skew (z : Vec d) {r : ℝ} (hr : 0 < r) (hk : Continuous k)
    (hs : ∀ x, matTranspose (k x) = -k x) : skewOn (openCube z r) k :=
  ⟨Eventually.of_forall hs, cube_memLp (holdercut_applyMat_uniformContinuous.continuous.comp hk) z hr⟩

theorem weak_load {F : ScalarL2 Q} (hF : ⇑F =ᵐ[volume.restrict Q] f)
    (hv : represents Q ν b k f v) :
    ∃ u : H10Function Q, IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => F x - b * u.toH1Function.toFun x) u.toH1Function ∧
      ⇑u.toH1Function.toScalarL2 =ᵐ[volume.restrict Q] v ∧
      solves ν b k F 0 u.toH1Function := by
  obtain ⟨u, hu, hw⟩ := hv.2.2
  have hw' : IsScalarForcedWeakSolution (fun x => ν • (1 : Mat d) + k x) Q
      (fun x => F x - b * u.toH1Function.toFun x) u.toH1Function := by
    apply IsScalarForcedWeakSolution.congr_datum hw
    filter_upwards [hF] with x hx
    rw [hx]
  refine ⟨u, hw', u.toH1Function.coeFn_toScalarL2.trans hu, ?_⟩
  intro φ
  have hz : (∫ x in Q, vecDot ((0 : HilbertVectorL2 Q) x).toVec
      (φ.toH1Function.grad x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (HilbertVec d) 2 (volume.restrict Q)] with y hy
    change (0 : HilbertVectorL2 Q) y = (0 : HilbertVec d) at hy
    rw [hy, show (0 : HilbertVec d).toVec = 0 from rfl, vecDot_zero_left]
    rfl
  rw [hz, sub_zero]
  exact hw'.2 φ

theorem compare_cube (hc : comparisonStmt) (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {H : ℕ → SmoothStream d} (hh : Controlled H k)
    (hk : Continuous k) (hs : ∀ x, matTranspose (k x) = -k x)
    {ν : Ioi (0 : ℝ)} {a : ℕ → Ioi (0 : ℝ)} (ha : Tendsto a atTop (𝓝 ν))
    (hb : 0 < b) (F : ScalarL2 (openCube z r))
    (u : H10Function (openCube z r)) (hu : solves ν b k F 0 u.toH1Function)
    (w : ℕ → H10Function (openCube z r))
    (hw : ∀ n, solves (a n) b (H n).1 F 0 (w n).toH1Function) :
    Tendsto (fun n => (w n).toH1Function.toScalarL2) atTop (𝓝 u.toH1Function.toScalarL2) := by
  have hQ := killed_openCube_domain z r
  have hK := hQ.isBoundedDomain.isBounded.isCompact_closure
  have hconv : TendstoLocallyUniformly (fun n => (H n).1) k atTop := hh.1
  have hdist : Tendsto (fun n => streamDist (openCube z r) (H n).1 k) atTop (𝓝 0) := by
    have he (n : ℕ) := (holdercut_applyMat_uniformContinuous.continuous.comp
      ((H n).2.1.continuous.sub hk)).aestronglyMeasurable (μ := volume.restrict (openCube z r))
    have heq (n : ℕ) : streamDist (openCube z r) (H n).1 k = eLpNormEssSup
        (fun x => HilbertVec.applyMat ((H n).1 x - k x)) (volume.restrict (openCube z r)) :=
      eLpNorm_exponent_top (he n)
    simp_rw [heq]
    exact essSup_sub_tendsto_zero hQ.isOpen.measurableSet
      (((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
        (hconv.tendstoLocallyUniformlyOn)).mono subset_closure)
  exact (((hc d hd z r hr).2 b hb.le).2 ν ν.property k (continuous_skew z hr hk hs)
    F 0 u hu (fun n => (a n).val) (fun n => (H n).1) (fun _ => F) (fun _ => 0) w
    (fun n => ⟨(a n).property, continuous_skew z hr (H n).2.1.continuous (H n).2.2.2, hw n⟩)
    (continuous_subtype_val.continuousAt.tendsto.comp ha) hdist tendsto_const_nhds tendsto_const_nhds).1

end SpontaneousStochasticity.Deductions.Approximation
