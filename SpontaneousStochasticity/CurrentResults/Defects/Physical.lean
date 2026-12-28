module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
import SpontaneousStochasticity.Cellpair.TrialEnergy
import SpontaneousStochasticity.Domain.ViscousEnergy
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Tiling.CubeCoordinates
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # Physical currents on a cube inside the generator domain

We restrict the weak equation of the given unit solutions. This keeps both the
family and the viscosities fixed when changing the cube or the test function.
-/

public section

namespace SpontaneousStochasticity.CurrentResults.Defects

open Filter Homogenization Homogenization.Book.Ch02 MeasureTheory Resolvent Set TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

theorem cube_domain (d : ℕ) (M : ℕ+) :
    IsOpenBoundedConvexDomain (triadicCube d M : Set (Vec d)) :=
  killed_openCube_domain 0 _

/-- On a subcube the weak equation gives an L² current with source equal
to the load minus the solution. Its energy is bounded by the energy on G. -/
theorem physical_current (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (M : ℕ+) (hW : triadicCube d M ≤ G)
    (f : ScalarL2 (G : Set (Vec d))) (ν : PosReal) (w : H1Function (G : Set (Vec d)))
    (hw : UnitSolution (anchoredStream hg k) G f ν w)
    (hn : ‖w.toScalarL2‖ ≤ ‖f‖)
    (hgrad : 2 * ν.1 * ‖w.gradToHilbertVectorL2‖ ^ 2 ≤ ‖f‖ ^ 2) :
    let Q := triadicCube d M
    ∃ J : CurrentWithDivergence Q,
      (∀ᵐ x ∂volume.restrict (Q : Set (Vec d)),
        J.1.1 x = HilbertVec.ofVec
          (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (w.grad x))) ∧
      (∀ᵐ x ∂volume.restrict (Q : Set (Vec d)), J.1.2 x = f x - w.toScalarL2 x) ∧
      ‖J.1.2‖ ≤ 2 * ‖f‖ ∧
      (currentEnergy hg k ν (w.restrict Q.isOpen hW) J).toReal ≤ ‖f‖ ^ 2 := by
  intro Q
  have hne : (Q : Set (Vec d)).Nonempty := by
    rw [show (Q : Set (Vec d)) = _ from (Tiling.tiling_cubeDomain_origin_eq_triadicCube d M).symm]
    exact (cubeDomain _).nonempty
  let W : Domain d := ⟨Q, cube_domain d M, hne⟩
  let a := fun x => ν.1 • (1 : Mat d) + anchoredStream hg k x
  let v := w.toScalarL2
  let μ := volume.restrict (Q : Set (Vec d))
  have hμ : μ ≤ volume.restrict (G : Set (Vec d)) := Measure.restrict_mono hW le_rfl
  let V := w.restrict Q.isOpen hW
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity W.isDomain ν.2
    (killed_anchoredStream_skew hg k) (killed_anchoredStream_continuous hg k).continuousOn
  have hp : MemLp (fun x => HilbertVec.ofVec (matVecMul (a x) (w.grad x))) 2 μ :=
    (HilbertVec.ofVecL d).comp_memLp'
      (memVectorL2_matVecMul_of_isEllipticFieldOn hEll V.grad_memVectorL2)
  have hgmem := (Lp.memLp (f - v)).mono_measure hμ
  let p := hp.toLp _
  let g := hgmem.toLp _
  have hgae : ⇑g =ᵐ[μ] fun x => f x - v x :=
    hgmem.coeFn_toLp.trans ((Lp.coeFn_sub f v).filter_mono (ae_mono hμ))
  have hweak (φ : 𝓓(Q, ℝ)) :
      (∫ x in (Q : Set (Vec d)), ∑ i, p x i * fderiv ℝ (⇑φ) x (basisVec i)) =
        ∫ x in (Q : Set (Vec d)), g x * φ x := by
    let ψ : 𝓓(G, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hW⟩
    let E (x : Vec d) := vecDot (matVecMul (a x) (w.grad x))
      (fun i => fderiv ℝ (⇑φ) x (basisVec i))
    let F (x : Vec d) := (f x - v x) * φ x
    have hrestrict (b : Vec d → ℝ) (hb : ∀ x ∉ (Q : Set (Vec d)), b x = 0) :
        (∫ x in (Q : Set (Vec d)), b x) = ∫ x in (G : Set (Vec d)), b x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hb,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hb x (fun H => hx (hW H)))]
    have hE (x : Vec d) (hx : x ∉ (Q : Set (Vec d))) : E x = 0 := by
      simp only [E, fderiv_of_notMem_tsupport ℝ (fun ht => hx (φ.tsupport_subset ht)),
        zero_apply, vecDot, mul_zero, Finset.sum_const_zero]
    have hF (x : Vec d) (hx : x ∉ (Q : Set (Vec d))) : F x = 0 := by
      simp only [F, image_eq_zero_of_notMem_tsupport (fun ht => hx (φ.tsupport_subset ht)), mul_zero]
    calc
      _ = ∫ x in (Q : Set (Vec d)), E x := by
        apply integral_congr_ae
        filter_upwards [hp.coeFn_toLp] with x hx
        change p x = _ at hx
        rw [hx]
        rfl
      _ = ∫ x in (Q : Set (Vec d)), F x := by
        rw [hrestrict E hE, hrestrict F hF]
        have hψ := hw.2 ψ
        change (∫ x in (G : Set (Vec d)), (v x - f x) * φ x) =
          -(∫ x in (G : Set (Vec d)), E x) at hψ
        rw [← neg_eq_iff_eq_neg.mpr hψ, ← integral_neg]
        exact integral_congr_ae (.of_forall fun x => by dsimp only [F]; ring)
      _ = _ := integral_congr_ae (hgae.mono fun _ hx => congrArg (· * _) hx.symm)
  let J : CurrentWithDivergence Q := ⟨(p, g), hweak⟩
  refine ⟨J, hp.coeFn_toLp, hgae, ?_, ?_⟩
  · calc
      ‖g‖ ≤ ‖f - v‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgmem.coeFn_toLp]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμ)
      _ ≤ ‖f‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ 2 * ‖f‖ := by rw [two_mul]; exact add_le_add le_rfl hn
  · obtain ⟨hi, _, he⟩ := Domain.domain_physical_current_energy hg k ν W hW w J
      hp.coeFn_toLp W (by rfl)
    have hpos := Domain.domain_physical_current_density hg k ν W V J hp.coeFn_toLp
    have hn' := hpos.mono fun x hx => le_trans (mul_nonneg
      (mul_nonneg (by norm_num) ν.2.le) (vecNormSq_nonneg _)) hx.ge
    have hread := Cellpair.currentEnergy_eq_cellpair_lintegral hg k W ν V J
    exact (congrArg ENNReal.toReal hread).trans_le
      ((integral_eq_lintegral_of_nonneg_ae hn' hi.aestronglyMeasurable).symm.trans_le
        (he.trans hgrad))

/-- The windowed viscous energy is integrable at every positive viscosity. -/
theorem window_integrable (χ : 𝓓(G, ℝ)) (ν : PosReal) (w : H1Function (G : Set (Vec d))) :
    IntegrableOn (fun x => χ x * ν.1 * vecNormSq (w.grad x)) (G : Set (Vec d)) := by
  let F := w.gradToHilbertVectorL2
  have he : (fun x => ‖F x‖ ^ 2) =ᵐ[volume.restrict (G : Set (Vec d))]
      fun x => vecNormSq (w.grad x) := by
    filter_upwards [w.coeFn_gradToHilbertVectorL2] with x hx
    change F x = HilbertVec.ofVec (w.grad x) at hx
    rw [hx, HilbertVec.norm_sq_ofVec]
    rfl
  have hi := ((Lp.memLp F).norm.integrable_sq).congr he
  obtain ⟨B, hB⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  simpa only [IntegrableOn, mul_assoc] using (hi.const_mul ν.1).bdd_mul
    χ.continuous.aestronglyMeasurable (.of_forall hB)

end SpontaneousStochasticity.CurrentResults.Defects
