module

public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.PotentialSolenoidal
public import Homogenization.CoarseGraining.Definitions
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.SmoothLimit
import Homogenization.Sobolev.H1.BasicLemmas
import SpontaneousStochasticity.Trace.Density

/-! # The cell pairing with a weak current and an arbitrary-trace potential -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory TopologicalSpace Filter
open scoped Distributions ENNReal

private theorem current_memVectorL2_cellpair {d : ℕ} {Q : Opens (Vec d)}
    (j : CurrentWithDivergence Q) :
    MemVectorL2 (Q : Set (Vec d)) (fun x i => j.1.1 x i) :=
  ((HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap.comp_memLp'
    (Lp.memLp j.1.1))

private theorem tendsto_cellpair_integral_mul {d : ℕ} {U : Set (Vec d)}
    {u : Vec d → ℝ} {F : ℕ → Vec d → ℝ} {G : Vec d → ℝ}
    (hu : MemScalarL2 U u) (hF : ∀ n, MemScalarL2 U (F n)) (hG : MemScalarL2 U G)
    (hlim : Tendsto (fun n => eLpNorm (fun x => F n x - G x) 2 (volumeMeasureOn U))
      atTop (nhds 0)) :
    Tendsto (fun n => ∫ x in U, u x * F n x) atTop (nhds (∫ x in U, u x * G x)) :=
  tendsto_integral_mul_of_tendsto_toScalarL2 hu hF hG
    (tendsto_toScalarL2_of_tendsto_eLpNorm hF hG hlim)

/-- The defining distributional pairing extends to all zero-trace
Sobolev functions. The second component of `CurrentWithDivergence` is
the negative divergence. -/
theorem integral_cellpair_current_test {d : ℕ} {Q : Opens (Vec d)}
    (j : CurrentWithDivergence Q) (w : H10Function (Q : Set (Vec d))) :
    (∫ x in (Q : Set (Vec d)), vecDot (fun i => j.1.1 x i) (w.toH1Function.grad x)) =
      ∫ x in (Q : Set (Vec d)), j.1.2 x * w.toH1Function.toFun x := by
  let U := (Q : Set (Vec d))
  let test (n : ℕ) : 𝓓(Q, ℝ) :=
    ⟨w.approx n, w.approx_smooth n, w.approx_hasCompactSupport n, w.approx_support_subset n⟩
  let wn (n : ℕ) : H10Function U := H10Function.ofContDiff Q.isOpen (w.approx_smooth n)
    (w.approx_hasCompactSupport n) (w.approx_support_subset n)
  have hj := current_memVectorL2_cellpair j
  have hright : Tendsto (fun n => ∫ x in U, j.1.2 x * w.approx n x) atTop
      (nhds (∫ x in U, j.1.2 x * w.toH1Function.toFun x)) :=
    tendsto_cellpair_integral_mul (Lp.memLp j.1.2) (fun n => (wn n).toH1Function.memL2)
      w.toH1Function.memL2 w.tendsto_approx
  have hcoord (i : Fin d) : Tendsto
      (fun n => ∫ x in U, j.1.1 x i * fderiv ℝ (w.approx n) x (basisVec i)) atTop
      (nhds (∫ x in U, j.1.1 x i * w.toH1Function.grad x i)) :=
    tendsto_cellpair_integral_mul (hj.eval i) (fun n => (wn n).toH1Function.gradMemL2 i)
      (w.toH1Function.gradMemL2 i) (w.tendsto_approx_grad i)
  have hterm (n : ℕ) :
      ∑ i : Fin d, (∫ x in U, j.1.1 x i * fderiv ℝ (w.approx n) x (basisVec i)) =
        ∫ x in U, j.1.2 x * w.approx n x := by
    rw [← integral_finsetSum Finset.univ
      (f := fun i x => j.1.1 x i * fderiv ℝ (w.approx n) x (basisVec i))]
    · exact j.2 (test n)
    · intro i _
      exact (hj.eval i).integrable_mul ((wn n).toH1Function.gradMemL2 i)
  have hleft := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => hcoord i)
  unfold vecDot
  rw [integral_finsetSum Finset.univ (f := fun i x => j.1.1 x i * w.toH1Function.grad x i)]
  · exact tendsto_nhds_unique (hleft.congr hterm) hright
  · intro i _
    exact (hj.eval i).integrable_mul (w.toH1Function.gradMemL2 i)

private theorem cellpair_vecDot_integrable {d : ℕ} {U : Set (Vec d)}
    {F G : Vec d → Vec d} (hF : MemVectorL2 U F) (hG : MemVectorL2 U G) :
    IntegrableOn (fun x => vecDot (F x) (G x)) U volume :=
  integrable_finsetSum _ (fun i _ => (hF.eval i).integrable_mul (hG.eval i))

private theorem integral_cellpair_vecDot_const {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (hvol : (volume U).toReal ≠ 0)
    {F : Vec d → Vec d} (hF : MemVectorL2 U F) (b : Vec d) :
    (∫ x in U, vecDot (F x) b) = (volume U).toReal * vecDot (volumeAverageVec U F) b := by
  unfold vecDot volumeAverageVec volumeAverage
  rw [integral_finsetSum Finset.univ (f := fun i x => F x i * b i)
      (fun i _ => ((hF.eval i).integrable (by norm_num)).mul_const (b i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hvol, one_mul]

/-- The swapped pairing is the volume times the two mean pairings, plus
the pairing of the zero-trace corrector with the negative divergence. -/
theorem integral_cellpair_swapped_eq {d : ℕ} {Q : Opens (Vec d)}
    {z : Vec d} {r : ℝ} (hr : 0 < r) (hQ : (Q : Set (Vec d)) = openCube z r)
    (v : H1Function (Q : Set (Vec d))) (j : CurrentWithDivergence Q)
    (w : H10Function (Q : Set (Vec d))) (p b : Vec d) {ξ : Vec d → Vec d}
    (hξ : MemVectorL2 (Q : Set (Vec d)) ξ)
    (hξsol : IsSolenoidalZeroNormalTraceOn (Q : Set (Vec d)) ξ) :
    (∫ x in (Q : Set (Vec d)), vecDot (v.grad x) (b + ξ x) +
        vecDot (fun i => j.1.1 x i) (p + w.toH1Function.grad x)) =
      (volume (Q : Set (Vec d))).toReal *
        (vecDot (volumeAverageVec (Q : Set (Vec d)) v.grad) b +
          vecDot (volumeAverageVec (Q : Set (Vec d)) (fun x i => j.1.1 x i)) p) +
        ∫ x in (Q : Set (Vec d)), j.1.2 x * w.toH1Function.toFun x := by
  let U := (Q : Set (Vec d))
  let J : Vec d → Vec d := fun x i => j.1.1 x i
  have hU : IsOpenBoundedConvexDomain U := by
    change IsOpenBoundedConvexDomain (Q : Set (Vec d))
    rw [hQ]
    exact Trace.trace_openCube_domain z r
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hz : z ∈ U := by
    change z ∈ (Q : Set (Vec d))
    rw [hQ]
    intro i _
    exact ⟨sub_lt_self _ (half_pos hr), lt_add_of_pos_right _ (half_pos hr)⟩
  have hvol : (volume U).toReal ≠ 0 :=
    (ENNReal.toReal_pos (Q.isOpen.measure_pos volume ⟨z, hz⟩).ne'
      hU.volume_lt_top.ne).ne'
  have hj : MemVectorL2 U J := current_memVectorL2_cellpair j
  have hv := v.grad_memVectorL2
  have hw := w.toH1Function.grad_memVectorL2
  have hb : MemVectorL2 U (fun _ => b) := memLp_const _
  have hp : MemVectorL2 U (fun _ => p) := memLp_const _
  have hleft := integral_add (f := fun x => vecDot (v.grad x) b)
    (g := fun x => vecDot (v.grad x) (ξ x))
    (cellpair_vecDot_integrable hv hb) (cellpair_vecDot_integrable hv hξ)
  have hright := integral_add (f := fun x => vecDot (J x) p)
    (g := fun x => vecDot (J x) (w.toH1Function.grad x))
    (cellpair_vecDot_integrable hj hp) (cellpair_vecDot_integrable hj hw)
  change (∫ x in U, vecDot (v.grad x) (b + ξ x) +
      vecDot (J x) (p + w.toH1Function.grad x)) =
    (volume U).toReal * (vecDot (volumeAverageVec U v.grad) b +
      vecDot (volumeAverageVec U J) p) + ∫ x in U, j.1.2 x * w.toH1Function.toFun x
  have hξzero : (∫ x in U, vecDot (v.grad x) (ξ x)) = 0 := by
    simpa only [vecDot_comm (v.grad _) (ξ _)] using hξsol v
  have hcur : (∫ x in U, vecDot (J x) (w.toH1Function.grad x)) =
      ∫ x in U, j.1.2 x * w.toH1Function.toFun x := integral_cellpair_current_test j w
  simp_rw [vecDot_add_right]
  rw [integral_add
    (f := fun x => vecDot (v.grad x) b + vecDot (v.grad x) (ξ x))
    (g := fun x => vecDot (J x) p + vecDot (J x) (w.toH1Function.grad x))
    ((cellpair_vecDot_integrable hv hb).add (cellpair_vecDot_integrable hv hξ))
    ((cellpair_vecDot_integrable hj hp).add (cellpair_vecDot_integrable hj hw)),
    hleft, hright, hξzero, add_zero, hcur,
    integral_cellpair_vecDot_const hvol hv, integral_cellpair_vecDot_const hvol hj, mul_add]
  ring

end SpontaneousStochasticity.Cellpair
