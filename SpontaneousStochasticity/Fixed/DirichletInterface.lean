module

public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Affine.Setup
public import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
import SpontaneousStochasticity.Resolvent.Killed.MeasurableVariational

/-! # The affine Dirichlet correction on the fixed-cutoff cube -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Interfaces.Fixed
open DivergenceFormProcess.Form ZeroTraceSobolev Resolvent
open scoped ENNReal

private theorem fixed_zeroTrace_flux_solution_iff {d : ℕ} [NeZero d] {Q : Set (Vec d)}
    {a : CoeffField d} {ν L : ℝ} (hν : 0 < ν)
    (hQ : IsOpenBoundedConvexDomain Q) (ha : IsEllipticFieldOn ν L Q a)
    (e : Vec d) (hG : MemVectorL2 Q (fun x => matVecMul (a x) e)) (w : H10Function Q) :
    IsZeroTraceDirichletRhsWeakSolution a Q w (fun x => -matVecMul (a x) e) ↔
      ofH10Function w = Resolvent.killedLoadSolution hQ hν (le_refl 0) ha
        (0, toHilbertVectorL2OfVecField hG) := by
  rw [← Resolvent.killedLoadSolution_spec hQ hν (le_refl 0) ha]
  have h (v : H10Function Q) :
      coefficientPairing a Q (gradient (ofH10Function w)) (gradient (ofH10Function v)) =
          -inner ℝ (toHilbertVectorL2OfVecField hG) (gradient (ofH10Function v)) ↔
        (∫ x in Q, vecDot (matVecMul (a x) (w.toH1Function.grad x)) (v.toH1Function.grad x)) =
          ∫ x in Q, vecDot (- matVecMul (a x) e) (v.toH1Function.grad x) := by
    rw [Resolvent.killed_coefficientPairing_lifts, gradient_ofH10Function,
      show v.gradToHilbertVectorL2 = toHilbertVectorL2OfVecField v.toH1Function.grad_memVectorL2 from rfl,
      inner_toHilbertVectorL2OfVecField_eq_integral]
    simp only [vecDot_neg_left, integral_neg]
  simp only [zero_mul, zero_add, inner_zero_left, zero_sub]
  constructor
  · intro hw v
    obtain ⟨v₀, rfl⟩ := Resolvent.killed_exists_h10_lift hQ v
    exact (h v₀).mpr (hw v₀)
  · intro hw v
    exact (h v).mp (hw (ofH10Function v))

/-- The correction to the affine boundary datum has one unique scalar
L² class, identified by the weak zero-trace problem. -/
theorem existsUnique_fixed_dirichlet_corrector {d : ℕ} [NeZero d]
    (n : ℤ) (a : CoeffField d) (e : Vec d) {ν L : ℝ} (hν : 0 < ν)
    (ha : IsEllipticFieldOn ν L (openCube (0 : Vec d) ((3 : ℝ) ^ n)) a) :
    ∃! w, isFixedCutoffDirichletCorrector n a e w := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  let l := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  have hG : MemVectorL2 Q (fun x => matVecMul (a x) e) := by
    have hh := memVectorL2_matVecMul_of_isEllipticFieldOn ha l.grad_memVectorL2
    simpa only [l, H1Function.affineOnIsSobolevRegularDomain_grad] using hh
  let u := Resolvent.killedLoadSolution hQ hν (le_refl 0) ha (0, toHilbertVectorL2OfVecField hG)
  obtain ⟨v, hv⟩ := Resolvent.killed_exists_h10_lift hQ u
  refine ⟨toL2 u, ⟨v, ?_, (fixed_zeroTrace_flux_solution_iff hν hQ ha e hG v).mpr hv⟩, ?_⟩
  · rw [← hv, toL2_ofH10Function]
    exact v.toH1Function.coeFn_toScalarL2
  · rintro w ⟨v', hw, hv'⟩
    have hu := (fixed_zeroTrace_flux_solution_iff hν hQ ha e hG v').mp hv'
    change ofH10Function v' = u at hu
    apply Lp.ext
    rw [← hu, toL2_ofH10Function]
    exact hw.trans v'.toH1Function.coeFn_toScalarL2.symm

private theorem fixed_measurable_test_pairing {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → CoeffField d} (ha : Measurable (Function.uncurry a))
    (Q : Set (Vec d)) (g h : Vec d → Vec d) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun ω => ∫ x in Q, vecDot (matVecMul (a ω x) (g x)) (h x)) := by
  have hm : Measurable (fun p : Ω × Vec d => vecDot (matVecMul (a p.1 p.2) (g p.2)) (h p.2)) := by
    simp only [vecDot, matVecMul]
    refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ?_
    · refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
      · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ha)
      · exact (measurable_pi_apply j).comp (hg.comp measurable_snd)
    · exact (measurable_pi_apply i).comp (hh.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable

private theorem fixed_measurable_weak_pairing {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → CoeffField d} (ha : Measurable (Function.uncurry a))
    (Q : Set (Vec d)) (G H : Vec d → Vec d)
    (hG : AEStronglyMeasurable G (volumeMeasureOn Q))
    (hH : AEStronglyMeasurable H (volumeMeasureOn Q)) :
    Measurable (fun ω => ∫ x in Q, vecDot (matVecMul (a ω x) (G x)) (H x)) := by
  have he (ω : Ω) : (∫ x in Q, vecDot (matVecMul (a ω x) (G x)) (H x)) =
      ∫ x in Q, vecDot (matVecMul (a ω x) (hG.mk G x)) (hH.mk H x) := by
    apply integral_congr_ae
    filter_upwards [hG.ae_eq_mk, hH.ae_eq_mk] with x hx hy
    rw [hx, hy]
  simp_rw [he]
  exact fixed_measurable_test_pairing ha Q _ _ hG.stronglyMeasurable_mk.measurable
    hH.stronglyMeasurable_mk.measurable

/-- The unique affine Dirichlet correction is measurable as an L² class on
the sample carrier. No measurability of a chosen Sobolev representative is required. -/
theorem measurable_fixed_dirichlet_corrector {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (n : ℤ) (ν : {v : ℝ // 0 < v}) (a : Ω → CoeffField d) (e : Vec d)
    (ha : Measurable (Function.uncurry a))
    (hell : ∀ ω, ∃ L, IsEllipticFieldOn ν.1 L (openCube (0 : Vec d) ((3 : ℝ) ^ n)) (a ω)) :
    ∃ w : Ω → ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ n)),
      Measurable w ∧ ∀ ω, isFixedCutoffDirichletCorrector n (a ω) e (w ω) := by
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ n)
  let hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ n)
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  let ℓ := H1Function.affineOnIsSobolevRegularDomain hQ.isSobolevRegularDomain e
  choose L hE using hell
  have hG (ω : Ω) : MemVectorL2 Q (fun x => matVecMul (a ω x) e) := by
    simpa only [ℓ, H1Function.affineOnIsSobolevRegularDomain_grad] using
      memVectorL2_matVecMul_of_isEllipticFieldOn (hE ω) ℓ.grad_memVectorL2
  let u (ω : Ω) := Resolvent.killedLoadSolution hQ ν.2 (le_refl 0) (hE ω)
    (0, toHilbertVectorL2OfVecField (hG ω))
  let R (ω : Ω) (z v : ZeroTraceSobolev Q) :=
    coefficientPairing (a ω) Q (gradient z) (gradient v) +
      inner ℝ (toHilbertVectorL2OfVecField (hG ω)) (gradient v)
  have hR (z v : ZeroTraceSobolev Q) : Measurable (fun ω => R ω z v) := by
    obtain ⟨z₀, rfl⟩ := Resolvent.killed_exists_h10_lift hQ z
    obtain ⟨v₀, rfl⟩ := Resolvent.killed_exists_h10_lift hQ v
    have he (ω : Ω) : R ω (ofH10Function z₀) (ofH10Function v₀) =
        (∫ x in Q, vecDot (matVecMul (a ω x) (z₀.toH1Function.grad x)) (v₀.toH1Function.grad x)) +
        ∫ x in Q, vecDot (matVecMul (a ω x) e) (v₀.toH1Function.grad x) := by
      unfold R
      rw [Resolvent.killed_coefficientPairing_lifts, gradient_ofH10Function,
        show v₀.gradToHilbertVectorL2 = toHilbertVectorL2OfVecField v₀.toH1Function.grad_memVectorL2 from rfl,
        inner_toHilbertVectorL2OfVecField_eq_integral]
    simp_rw [he]
    exact (fixed_measurable_weak_pairing ha Q _ _ z₀.toH1Function.grad_memVectorL2.aestronglyMeasurable
      v₀.toH1Function.grad_memVectorL2.aestronglyMeasurable).add
      (fixed_measurable_weak_pairing ha Q (fun _ => e) _ aestronglyMeasurable_const
        v₀.toH1Function.grad_memVectorL2.aestronglyMeasurable)
  have hu : Measurable u := by
    apply Resolvent.killed_measurable_variational hR
    intro ω
    refine ⟨shiftedBilin (hE ω) 0, Resolvent.killed_shiftedBilin_coercive hQ ν.2 le_rfl (hE ω), ?_⟩
    intro z v
    have hs := (Resolvent.killedLoadSolution_spec hQ ν.2 le_rfl (hE ω)
      0 (toHilbertVectorL2OfVecField (hG ω)) (u ω)).mpr rfl v
    simp only [zero_mul, zero_add, inner_zero_left, zero_sub] at hs
    change coefficientPairing (a ω) Q (gradient (u ω)) (gradient v) = _ at hs
    rw [map_sub, sub_apply, shiftedBilin_apply, shiftedBilin_apply]
    simp only [zero_mul, zero_add, hs, sub_neg_eq_add, R]
  refine ⟨fun ω => toL2 (u ω), toL2.continuous.measurable.comp hu, fun ω => ?_⟩
  obtain ⟨v, hv⟩ := Resolvent.killed_exists_h10_lift hQ (u ω)
  refine ⟨v, ?_, (fixed_zeroTrace_flux_solution_iff ν.2 hQ (hE ω) e (hG ω) v).mpr hv⟩
  change ((toL2 (u ω) : ScalarL2 Q) : Vec d → ℝ) =ᵐ[volumeMeasureOn Q] v.toH1Function.toFun
  rw [← hv, toL2_ofH10Function]
  exact v.toH1Function.coeFn_toScalarL2

end SpontaneousStochasticity.Fixed
