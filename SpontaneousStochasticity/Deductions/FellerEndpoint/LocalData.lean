module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.PathResults.Interfaces.Elliptic
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Domain.ViscousEnergy
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.CurrentResults.Factors.Main
import SpontaneousStochasticity.CurrentResults.Gradient.Main
import SpontaneousStochasticity.CurrentResults.Defects.Dyadic
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Ambient.CoefficientFieldHilbert
import Mathlib.MeasureTheory.Function.L2Space

/-! # Local currents and their negative Sobolev estimates -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open CurrentResults Filter Homogenization MeasureTheory TopologicalSpace Set Yaglom
open DivergenceFormProcess.Form Homogenization.Book.Ch02 Resolvent
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

/-- A bounded local weak solution carries its physical current with an L² source. -/
theorem local_physical (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    (ν : PosReal) (hG : IsOpenBoundedConvexDomain (G : Set (Vec d)))
    (f : ScalarL2 (G : Set (Vec d))) (w : H1Function (G : Set (Vec d)))
    (hw : IsScalarForcedWeakSolution
      (fun x => ν.1 • (1 : Mat d) + anchoredStream hg s x) (G : Set (Vec d))
      (fun x => f x - w x) w) :
    ∃ J : CurrentWithDivergence G,
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), J.1.1 x =
        HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg s x) (w.grad x))) ∧
      (∀ᵐ x ∂volume.restrict (G : Set (Vec d)), J.1.2 x = f x - w.toScalarL2 x) := by
  let a := fun x => ν.1 • (1 : Mat d) + anchoredStream hg s x
  let μ := volume.restrict (G : Set (Vec d))
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hG ν.2
    (killed_anchoredStream_skew hg s) (killed_anchoredStream_continuous hg s).continuousOn
  have hp : MemLp (fun x => HilbertVec.ofVec (matVecMul (a x) (w.grad x))) 2 μ :=
    (HilbertVec.ofVecL d).comp_memLp'
      (memVectorL2_matVecMul_of_isEllipticFieldOn hEll w.grad_memVectorL2)
  let p := hp.toLp _
  let g := f - w.toScalarL2
  have hgae : ⇑g =ᵐ[μ] fun x => f x - w.toScalarL2 x := Lp.coeFn_sub _ _
  refine ⟨⟨(p, g), ?_⟩, hp.coeFn_toLp, hgae⟩
  intro φ
  let test := H10Function.ofContDiff G.isOpen φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have ht := hw.2 test
  change (∫ x in (G : Set (Vec d)), vecDot (matVecMul (a x) (w.grad x))
    (fun i => fderiv ℝ (⇑φ) x (basisVec i))) = ∫ x in (G : Set (Vec d)), (f x - w x) * φ x at ht
  calc
    _ = ∫ x in (G : Set (Vec d)), vecDot (matVecMul (a x) (w.grad x))
        (fun i => fderiv ℝ (⇑φ) x (basisVec i)) := by
      apply integral_congr_ae
      filter_upwards [hp.coeFn_toLp] with x hx
      change p x = _ at hx
      rw [hx]
      rfl
    _ = _ := ht.trans (integral_congr_ae (by
      filter_upwards [hgae, w.coeFn_toScalarL2] with x hx hy
      rw [hx, hy]))

/-- The kinetic energy integral is the squared Hilbert gradient norm. -/
theorem integral_gradient_sq (w : H1Function (G : Set (Vec d))) :
    (∫ x in (G : Set (Vec d)), vecNormSq (w.grad x)) = ‖w.gradToHilbertVectorL2‖ ^ 2 := by
  let F := w.gradToHilbertVectorL2
  calc
    _ = ∫ x in (G : Set (Vec d)), inner ℝ (F x) (F x) := by
      apply integral_congr_ae
      filter_upwards [w.coeFn_gradToHilbertVectorL2] with x hx
      change F x = HilbertVec.ofVec (w.grad x) at hx
      rw [hx, real_inner_self_eq_norm_sq, HilbertVec.norm_sq_ofVec]
      rfl
    _ = inner ℝ F F := (L2.inner_def F F).symm
    _ = _ := real_inner_self_eq_norm_sq _

/-- The local negative Sobolev bound uses only the local energy and source. -/
theorem local_gradient_component (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    (ν : PosReal) (M : ℕ+) {K T A R : ℝ} {B : ℝ → ℝ} (hB : ∀ s, 0 ≤ B s)
    (hK : 0 ≤ K) (hKT : K ≤ T) (hR : 0 ≤ R)
    (hb : GradientBounds hg s ν M K (5 * γ / 4) A B)
    (w : H1Function (triadicCube d M : Set (Vec d)))
    (J : CurrentWithDivergence (triadicCube d M))
    (hJ : ‖J.1.2‖ ≤ 2 * R)
    (hE : (currentEnergy hg s ν w J).toReal ≤ R ^ 2)
    (i : Fin d) : HasSobolevNormLE (-(3 * γ / 4))
      ((triadicCube d M : Set (Vec d)).indicator (fun x => w.grad x i))
      (B (1 - 3 * γ / 4) * (Real.sqrt T * R + T * (2 * R))) := by
  let q := 1 - 3 * γ / 4
  have hq : 0 < q := by dsimp [q]; linarith [hg.2]
  have hq' : q < 1 - 5 * γ / 4 / 2 := by dsimp [q]; linarith [hg.1]
  obtain ⟨b, hb', hsum⟩ := (hb w J).2.2 q hq hq'
  have hi : b i ≤ Real.sqrt (∑ l, b l ^ 2) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (Finset.single_le_sum (fun l _ => sq_nonneg (b l)) (Finset.mem_univ i))))
  have hroot := (Real.sqrt_le_sqrt hE).trans_eq (Real.sqrt_sq hR)
  have hc := hb' i
  rw [show q - 1 = -(3 * γ / 4) by dsimp [q]; ring] at hc
  obtain ⟨U, V, hU, hV, hnorm⟩ := hc
  refine ⟨U, V, hU, hV, hnorm.trans (hi.trans (hsum.trans ?_))⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (Real.sqrt_le_sqrt hKT) hroot (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul hKT hJ (norm_nonneg _) (hK.trans hKT))) (hB q)

/-- For a physical current the energy on the local cube is twice the molecular energy. -/
theorem local_current_energy (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    (ν : PosReal) (M : ℕ+) (w : H1Function (triadicCube d M : Set (Vec d)))
    (J : CurrentWithDivergence (triadicCube d M))
    (hJ : ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), J.1.1 x =
      HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg s x) (w.grad x))) :
    (currentEnergy hg s ν w J).toReal ≤ 2 * ν.1 * ‖w.gradToHilbertVectorL2‖ ^ 2 := by
  let Q := triadicCube d M
  have hG := CurrentResults.Defects.cube_domain d M
  have hne : (Q : Set (Vec d)).Nonempty := by
    exact ⟨0, by
      change (0 : Vec d) ∈ openCube 0 ((3 : ℝ) ^ M.val)
      rw [Classical.openCube_eq_supBall _ (by positivity)]
      exact Metric.mem_ball_self (by positivity)⟩
  let W : Domain d := ⟨Q, hG, hne⟩
  obtain ⟨hi, _, he⟩ := SpontaneousStochasticity.Domain.domain_physical_current_energy
    hg s ν W (le_rfl : (Q : Set (Vec d)) ⊆ Q) w J hJ W (by rfl)
  have hpos := SpontaneousStochasticity.Domain.domain_physical_current_density hg s ν W w J hJ
  have hn := hpos.mono fun x hx => le_trans
    (mul_nonneg (mul_nonneg (by norm_num) ν.2.le) (vecNormSq_nonneg _)) hx.ge
  have hread := Cellpair.currentEnergy_eq_cellpair_lintegral hg s W ν w J
  exact (congrArg ENNReal.toReal hread).trans_le
      ((integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable).symm.trans_le he)

end SpontaneousStochasticity.Deductions.FellerEndpoint
