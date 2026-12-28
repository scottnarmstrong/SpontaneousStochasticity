module

public import SpontaneousStochasticity.Fixed.DirichletInterface
public import SpontaneousStochasticity.Defect.Class
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Blocks.FieldSymmetry
import SpontaneousStochasticity.Affine.OpenCubeApproximation
import SpontaneousStochasticity.Defect.DefectMeasurable
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Homogenization.CoarseGraining.ResponseIdentities.Foundations.Algebra

/-! # The measurable affine correction and its comparison with the defect -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Interfaces.Fixed
open scoped ENNReal

private theorem fixed_skew_coefficient_measurable {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) :
    Measurable (fun p : ShellSequence d × Vec d => ν • (1 : Mat d) + κ p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun x (ω : ShellSequence d) => κ ω x i j)
    (fun ω => (continuous_apply j).comp ((continuous_apply i).comp (hκ.2.1 ω)))
    (fun x => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply x).comp hκ.1)))
  exact measurable_const.add (h.comp measurable_swap)

private theorem fixed_symmPart_viscous_skew {d : ℕ} (ν : ℝ) (K : Mat d)
    (hK : K.transpose = -K) : symmPart (ν • (1 : Mat d) + K) = ν • 1 := by
  rw [symmPart_eq_smul_add_transpose, matTranspose, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, hK]
  rw [show ν • (1 : Mat d) + K + (ν • 1 + -K) = (2 * ν) • (1 : Mat d) by
    rw [mul_smul, two_smul]
    abel, smul_smul]
  rw [← mul_assoc]
  norm_num

private theorem fixed_dirichlet_weak_affine_sum {d : ℕ} {Q : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn Q)] (hQ : IsOpenBoundedConvexDomain Q)
    {ν L : ℝ} {a : CoeffField d} (ha : IsEllipticFieldOn ν L Q a) (e : Vec d)
    {v : H10Function Q}
    (hv : IsZeroTraceDirichletRhsWeakSolution a Q v (fun x => -matVecMul (a x) e)) :
    IsDivFormWeakSolutionOn a Q (H1Function.affineOnIsSobolevRegularDomain
      hQ.isSobolevRegularDomain e + v.toH1Function) 0 := by
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  intro w
  have hW := memVectorL2_matVecMul_of_isEllipticFieldOn ha v.toH1Function.grad_memVectorL2
  have hG := memVectorL2_matVecMul_of_isEllipticFieldOn ha ℓ.grad_memVectorL2
  have he (x : Vec d) : ℓ.grad x = e :=
    H1Function.affineOnIsSobolevRegularDomain_grad _ _ _
  have hw := hv w
  change (∫ x in Q, vecDot (matVecMul (a x) (v.toH1Function.grad x)) (w.toH1Function.grad x)) =
    ∫ x in Q, vecDot (-(matVecMul (a x) e)) (w.toH1Function.grad x) at hw
  change (∫ x in Q, vecDot (matVecMul (a x) ((ℓ + v.toH1Function).grad x)) (w.toH1Function.grad x)) = _
  simp only [H1Function.add_grad, matVecMul_add, vecDot_add_left, Pi.zero_apply,
    vecDot_zero_left, integral_zero, neg_zero]
  rw [integral_add (integrableOn_vecDot_of_memVectorL2 hG w.toH1Function.grad_memVectorL2)
    (integrableOn_vecDot_of_memVectorL2 hW w.toH1Function.grad_memVectorL2), hw]
  simp only [he, vecDot_neg_left, integral_neg, add_neg_cancel]

/-- On the shell carrier, the Dirichlet correction is identified by its
unique weak solution class and its normalized norm has the pathwise
affine-corrector bound. -/
theorem exists_fixed_dirichlet_observable_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : ProbabilityMeasure (ShellSequence d)}
      {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
      (hκ : Blocks.IsStationarySkewField P κ ρ) (ν s : {v : ℝ // 0 < v}) (e : Vec d),
      vecNormSq e = 1 → ∀ (n : ℤ)
        (w : ShellSequence d → Lp ℝ 2 (volumeMeasureOn (openCube (0 : Vec d) ((3 : ℝ) ^ n)))),
      (∀ᵐ ω ∂P.toMeasure, isFixedCutoffDirichletCorrector n
        (fun x => ν.1 • (1 : Mat d) + κ ω x) e (w ω)) →
      let f (ω : ShellSequence d) := (3 : ℝ) ^ (-n) *
        normalizedL2On (openCube 0 ((3 : ℝ) ^ n)) (w ω)
      let η := Interfaces.Defect.fixedCutoffDefect (Defect.finiteRangeCoeffFamily hκ ν) s n 0
      AEStronglyMeasurable f P.toMeasure ∧
        ∀ᵐ ω ∂P.toMeasure, f ω ≤ C * η ω * (1 + η ω) := by
  obtain ⟨C, hC, HC⟩ := Affine.exists_openCube_affine_corrector_decay d
  refine ⟨C, hC, ?_⟩
  intro P κ ρ hκ ν s e he n w hw f η
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let a (ω : ShellSequence d) (x : Vec d) := ν.1 • (1 : Mat d) + κ ω x
  let hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  have hE (ω : ShellSequence d) := exists_fixed_skew_elliptic_on_openCube ν (κ ω)
    (hκ.2.1 ω) (hκ.2.2.1 ω) 0 n
  obtain ⟨W, hW, hWsol⟩ := measurable_fixed_dirichlet_corrector n ν a e
    (fixed_skew_coefficient_measurable hκ ν.1) (fun ω => by
      obtain ⟨L, _, ha⟩ := hE ω
      exact ⟨L, ha⟩)
  constructor
  · have hm : Measurable (fun ω => (3 : ℝ) ^ (-n) * (‖W ω‖ / Real.sqrt ((volume Q).toReal))) :=
      (hW.norm.div_const _).const_mul _
    refine hm.stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [hw] with ω hs
    obtain ⟨L, _, ha⟩ := hE ω
    obtain ⟨w₀, _, hu⟩ := existsUnique_fixed_dirichlet_corrector n (a ω) e ν.2 ha
    have hh := (hu (w ω) hs).trans (hu (W ω) (hWsol ω)).symm
    change _ = (3 : ℝ) ^ (-n) * normalizedL2On Q (w ω)
    rw [hh, normalizedL2On_eq_toReal_eLpNorm_div (Lp.memLp (W ω)), Lp.norm_def]
  · filter_upwards [hw] with ω how
    obtain ⟨L, hL, ha⟩ := hE ω
    obtain ⟨v, hval, hv⟩ := how
    let ℓ := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
    let u := ℓ + v.toH1Function
    have htrace : HasZeroTraceDifferenceOn Q u ℓ := ⟨v, fun _ => rfl, fun _ => rfl⟩
    have hweak : IsDivFormWeakSolutionOn (a ω) Q u 0 :=
      fixed_dirichlet_weak_affine_sum hQ ha e hv
    have hs (x : Vec d) (_hx : x ∈ Q) : symmPart (a ω x) = ν.1 • (1 : Mat d) :=
      fixed_symmPart_viscous_skew ν.1 _ (hκ.2.2.1 ω x)
    have hh := (HC 0 n (a ω) ν.1 s.1 ν.2 s.2 ν.2 hL ha hs u ℓ e
      (H1Function.affineOnIsSobolevRegularDomain_grad _ _) hweak htrace).2
    rw [he, Real.sqrt_one, mul_one] at hh
    have hv' : (fun x => u.toFun x - ℓ.toFun x) = v.toH1Function.toFun := by
      funext x
      simp only [u, H1Function.add_toFun, add_sub_cancel_left]
    rw [hv', ← Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae hval, ← zpow_neg] at hh
    rw [fixed_physical_defect_eq hκ ν ω 0 n s.1 ν.2 hL ha] at hh
    exact hh

private theorem fixed_retained_dirichlet_existsUnique {d : ℕ} [NeZero d]
    (b : ℤ) (omitted flip : Finset ℤ) (sign : ℝ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) (n : ℤ) (ω : ShellSequence d) :
    ∃! w, isFixedCutoffDirichletCorrector n
      (fun x => ν.1 • (1 : Mat d) + sign • Blocks.retainedShellSum b omitted flip ω x) e w := by
  let k := Blocks.retainedShellSum b omitted flip ω
  have hc : Continuous (fun x => sign • k x) := k.continuous.const_smul sign
  have hs (x : Vec d) : matTranspose (sign • k x) = -(sign • k x) := by
    rw [matTranspose, Matrix.transpose_smul, Blocks.retainedShellSum_skew, smul_neg]
  obtain ⟨L, _, ha⟩ :=
    exists_fixed_skew_elliptic_on_openCube ν (fun x => sign • k x) hc hs 0 n
  exact existsUnique_fixed_dirichlet_corrector n _ e ν.2 ha

/-- All source field orientations have a unique affine Dirichlet correction
on the common shell carrier. -/
theorem fixed_source_dirichlet_corrector_existsUnique {d : ℕ} [NeZero d]
    {γ : ℝ} {m r : ℤ} {κ : ShellSequence d → Vec d → Mat d} {G}
    (hfield : isFixedCutoffField γ m r κ G)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) (n : ℤ) (ω : ShellSequence d) :
    ∃! w, isFixedCutoffDirichletCorrector n (fun x => ν.1 • (1 : Mat d) + κ ω x) e w := by
  obtain ⟨adjoint, hfield⟩ := hfield
  let sign : ℝ := if adjoint then -1 else 1
  rcases hfield with ⟨_, _, rfl⟩ | ⟨c₁, _, _, _, _, h₀, _, _, hfield⟩
  · exact fixed_retained_dirichlet_existsUnique m ∅ ∅ sign ν e n ω
  · rcases hfield with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
    all_goals exact fixed_retained_dirichlet_existsUnique _ _ _ sign ν e n ω

end SpontaneousStochasticity.Fixed
