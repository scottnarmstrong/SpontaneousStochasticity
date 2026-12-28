module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Carrier
public import SpontaneousStochasticity.Interfaces.Dirmean
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue
import SpontaneousStochasticity.Holdercut.Weak
import SpontaneousStochasticity.Fixed.DirichletCorrector
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import Algsuperdiff.Section5.Support.VecGauge

/-! # Affine Dirichlet error on the translated cutoff cube -/

public section

namespace SpontaneousStochasticity.Deductions.Trace

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Interfaces.Dirmean BlockExpansion Pairing
open scoped ENNReal

variable {d : ℕ} {y : Vec d} {j : ℤ} {a : CoeffField d} {p : Vec d}
  {u : H1Function (cube y j)}

private theorem scale_solution (hu : isDirichletCellPotential _ a p u) (t : ℝ) :
    isDirichletCellPotential _ a (t • p) (t • u) := by
  obtain ⟨⟨l,hl,hg,w,hw,hwg⟩,h⟩ := hu
  refine ⟨⟨t • l, fun x => ?_, fun x => ?_, t • w, fun x => ?_, fun x => ?_⟩, ?_⟩
  · simp only [H1Function.smul_toFun, hl, vecDot_smul_left]
  · simp only [H1Function.smul_grad, hg]
  · change t * u.toFun x = t * l.toFun x + t * w.toH1Function.toFun x
    rw [hw, mul_add]
  · change t • u.grad x = t • l.grad x + t • w.toH1Function.grad x
    rw [hwg, smul_add]
  · intro v
    simpa only [H1Function.smul_grad, matVecMul_smul, vecDot_smul_left, integral_const_mul,
      Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, mul_zero] using
      congrArg (fun r : ℝ => t * r) (h v)

private theorem same_value [NeZero d] {ν L : ℝ}
    (ha : IsEllipticFieldOn ν L (cube y j) a)
    {v : H1Function (cube y j)} (hu : isDirichletCellPotential _ a p u)
    (hv : isDirichletCellPotential _ a p v) :
    u.toFun =ᵐ[volume.restrict (cube y j)] v.toFun := by
  obtain ⟨⟨l,hl,hg,ht⟩,hw⟩ := hu
  obtain ⟨⟨k,hk,hkg,w,hv,hvg⟩,hw'⟩ := hv
  obtain ⟨_,_,_,H⟩ := Holdercut.holdercut_weak_exists_unique (by positivity) ha l
    (g := 0) MemLp.zero
  have ht' : HasZeroTraceDifferenceOn _ v l := by
    refine ⟨w,fun x => ?_,fun x => ?_⟩
    · rw [hv, hk, hl]
    · rw [hvg, hkg, hg]
  exact (H u ht hw).1.symm.trans (H v ht' hw').1

variable [NeZero d]

private theorem canonical {ν L : ℝ} (hν : 0 < ν)
    (ha : IsEllipticFieldOn ν L (cube y j) a)
    (hu : isDirichletCellPotential _ a p u) :
    (fun x => Affine.affineDirichletValue hν ha p x - vecDot p x) =ᵐ[volume.restrict (cube y j)]
      (fun x => u.toFun x - vecDot p x) := by
  obtain ⟨l,v,hl,hg,ht,hw,he⟩ := Affine.affine_dirichlet_value_has_lift hν ha p
  have hv : isDirichletCellPotential _ a p v := ⟨⟨l,hl,hg,ht⟩,hw⟩
  filter_upwards [same_value ha hv hu, v.coeFn_toScalarL2] with x hx hvx
  rw [← he, hvx, hx]

private theorem zero_value {ν L : ℝ} (ha : IsEllipticFieldOn ν L (cube y j) a)
    (hu : isDirichletCellPotential _ a 0 u) :
    normalizedL2On (cube y j) (fun x => u.toFun x - vecDot 0 x) = 0 := by
  have hz : isDirichletCellPotential _ a 0 (0 : H1Function (cube y j)) := by
    refine ⟨⟨0,fun x => ?_,fun x => rfl,0,fun x => ?_,fun x => ?_⟩,fun v => ?_⟩
    · simp [vecDot_zero_left]
    · exact (add_zero (0 : ℝ)).symm
    · exact (add_zero (0 : Vec d)).symm
    · simp [matVecMul_zero, vecDot_zero_left]
  have he : (fun x => u.toFun x - vecDot (0 : Vec d) x) =ᵐ[volume.restrict (cube y j)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [same_value ha hu hz] with x hx
    simp [hx, vecDot_zero_left]
  rw [Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae he]
  simp [normalizedL2On, volumeAverage]

/-- Lemma 4.9(i) on any representative, homogeneous in the boundary slope. -/
theorem corrector_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Set.Ioi (0 : ℝ)) (m j : ℤ) (y : Vec d) (b : Bool)
      (s : ℝ), 0 < s → ∀ (ω : ShellSequence d) (p : Vec d) (u : H1Function (cube y j)),
      isDirichletCellPotential _ (coeff ν m b ω) p u →
      let D := AffineGroup.defect ν m j y b s ω
      (3 : ℝ) ^ (-j) * normalizedL2On (cube y j) (fun x => u.toFun x - vecDot p x) ≤
        C * D * (1 + D) * vecNorm p := by
  obtain ⟨C,hC,H⟩ := Fixed.exists_fixed_dirichlet_corrector_bound d
  refine ⟨C,hC,?_⟩
  intro ν m j y b s hs ω p u hu D
  obtain ⟨L,hL,ha⟩ := Fixed.exists_fixed_skew_elliptic_on_openCube ν _
    (AffineGroup.signedContinuous m b ω) (AffineGroup.signedTranspose m b ω) y j
  change IsEllipticFieldOn ν.val L (cube y j) (coeff ν m b ω) at ha
  have hn := vecNorm_nonneg p
  rcases hn.eq_or_lt with hz | hp
  · have he := vecNormSq_eq_zero_iff.mp ((vecNorm_sq_eq_vecNormSq p).symm.trans
      (by rw [← hz, zero_pow (by decide : 2 ≠ 0)]))
    subst p
    rw [zero_value ha hu, ← hz, mul_zero, mul_zero]
  let e := (vecNorm p)⁻¹ • p
  have he : vecNormSq e = 1 := by
    rw [← vecNorm_sq_eq_vecNormSq, vecNorm_smul, abs_of_pos (by positivity),
      inv_mul_cancel₀ hp.ne', one_pow]
  have h := H y j _ ν.2 hs hL ha (fun x _ => AffineGroup.symmetric ν m b ω x) e he
  dsimp only at h
  rw [AffineGroup.physical_defect ν m j y b s ω hL ha,
    Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
      (canonical ν.2 ha (scale_solution hu (vecNorm p)⁻¹))] at h
  simp only [H1Function.smul_toFun, vecDot_smul_left, ← mul_sub,
    normalizedL2On_const_mul, abs_of_pos (inv_pos.mpr hp)] at h
  apply (div_le_iff₀ hp).mp
  rw [div_eq_mul_inv, mul_right_comm, mul_assoc]
  exact h

end SpontaneousStochasticity.Deductions.Trace
