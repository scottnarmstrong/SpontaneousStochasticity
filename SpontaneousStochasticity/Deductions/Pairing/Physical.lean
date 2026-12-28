module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
import SpontaneousStochasticity.Twoform.Flux
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Tiling.CubeCoordinates
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # Energy of the restricted viscous current in Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Pairing

open CurrentResults Filter Homogenization Homogenization.Book.Ch02 MeasureTheory Resolvent Set TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

private theorem streamLimit_skew {s : ℕ → Mat d} {k : Mat d}
    (hs : Tendsto s atTop (𝓝 k)) (hk : ∀ n, matTranspose (s n) = -s n) :
    matTranspose k = -k := by
  ext i l
  have he (i l : Fin d) : Continuous (fun A : Mat d => A i l) :=
    (continuous_apply l).comp (continuous_apply i)
  have h := (he l i).continuousAt.tendsto.comp hs
  have h' := (he i l).continuousAt.tendsto.comp hs
  apply tendsto_nhds_unique h
  apply h'.neg.congr
  intro n
  exact (congrArg (fun A : Mat d => A i l) (hk n)).symm

private theorem streamPartial_skew {s : ℕ → Mat d}
    (hs : ∀ n, matTranspose (s n) = -s n) (N : ℕ) :
    matTranspose (∑ n ∈ Finset.range N, s n) = -(∑ n ∈ Finset.range N, s n) := by
  change Matrix.transpose _ = _
  rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => hs n

private theorem streamSkew (hstream : StreamBounds) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (x : Vec d) :
    matTranspose (anchoredStream hgamma j x) = -anchoredStream hgamma j x := by
  obtain ⟨hl, hh⟩ := hstream.1 hgamma j
  have hl' := hl.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x)
  have hh' := hh.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x)
  have hkl := streamLimit_skew hl' (streamPartial_skew fun m => (j.1 (-(m : ℤ))).skew x)
  have hkh := streamLimit_skew hh' (streamPartial_skew fun m => by
    change Matrix.transpose (_ - _) = -(_ - _)
    rw [Matrix.transpose_sub, ← matTranspose, ← matTranspose,
      (j.1 ((m : ℤ) + 1)).skew, (j.1 ((m : ℤ) + 1)).skew]
    abel)
  unfold anchoredStream
  change Matrix.transpose (_ + _) = -(_ + _)
  rw [Matrix.transpose_add, ← matTranspose, ← matTranspose, hkl, hkh, neg_add]

/-- The constitutive law makes the residual exactly the molecular gradient. -/
private theorem energyBound (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (Q : Opens (Vec d)) (hW : Q ≤ G) (ν : PosReal)
    (w : H1Function (G : Set (Vec d))) (J : CurrentWithDivergence Q)
    (hJ : ∀ᵐ x ∂volume.restrict (Q : Set (Vec d)),
      J.1.1 x = HilbertVec.ofVec
        (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) (w.grad x))) :
    (currentEnergy hg k ν (w.restrict Q.isOpen hW) J).toReal ≤
      2 * ν.1 * ‖w.gradToHilbertVectorL2‖ ^ 2 := by
  let μ := volume.restrict (Q : Set (Vec d))
  let p := fun x => HilbertVec.ofVec (w.grad x)
  have he : currentResidual hg k (w.restrict Q.isOpen hW) J =ᵐ[μ] ν.1 • p := by
    filter_upwards [hJ] with x hx
    unfold currentResidual
    rw [hx, Twoform.twoform_matVecMul_viscous]
    change ν.1 • p x + HilbertVec.ofVec (matVecMul (anchoredStream hg k x) (w.grad x)) -
      HilbertVec.ofVec (matVecMul (anchoredStream hg k x) (w.grad x)) = ν.1 • p x
    exact add_sub_cancel_right _ _
  have hp : eLpNorm p 2 μ ≤ ENNReal.ofReal ‖w.gradToHilbertVectorL2‖ := by
    rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae w.coeFn_gradToHilbertVectorL2]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hW le_rfl)
  have hp' : eLpNorm p 2 μ ≠ ⊤ := (hp.trans_lt ENNReal.ofReal_lt_top).ne
  change (ENNReal.ofReal ν.1 * eLpNorm p 2 μ ^ 2 +
    (ENNReal.ofReal ν.1)⁻¹ * eLpNorm (currentResidual hg k (w.restrict Q.isOpen hW) J) 2 μ ^ 2).toReal ≤ _
  rw [eLpNorm_congr_ae he, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos ν.2,
    mul_pow, ← mul_assoc, sq (ENNReal.ofReal ν.1), ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ν.2).ne' ENNReal.ofReal_ne_top, one_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ν.2.le, ← two_mul, ← mul_assoc]
  have hnorm := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm 2)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ν.2.le)

/-- The containing cube is an admissible bounded convex domain. -/
theorem cube_domain (d : ℕ) (M : ℕ+) :
    IsOpenBoundedConvexDomain (triadicCube d M : Set (Vec d)) :=
  killed_openCube_domain 0 _

/-- On a subcube the weak equation gives an L² current with source equal
to the load minus the solution. Its energy is bounded by the energy on G. -/
theorem physical_current (hstream : StreamBounds) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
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
    (streamSkew hstream hg k) (streamContinuous hstream hg k).continuousOn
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
  · exact (energyBound hg k Q hW ν w J hp.coeFn_toLp).trans hgrad

end SpontaneousStochasticity.Deductions.Pairing
