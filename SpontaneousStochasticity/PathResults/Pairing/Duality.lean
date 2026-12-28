module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.PathResults.Pairing.Operator
import SpontaneousStochasticity.Sharp.Green.Duality
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Complex bilinear duality for killed transitions -/

public section

namespace SpontaneousStochasticity.PathResults.Pairing

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {z : Vec d} {r a h : ℝ}
  {f g : Wave d}

variable {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {L : Vec d → PathLaw d}

private def re (u : Space d) : Green.Space d :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (u x).re)
    (Complex.continuous_re.comp u.continuous) _ fun x =>
      (Complex.abs_re_le_norm _).trans (u.norm_coe_le_norm x)

private def im (u : Space d) : Green.Space d :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (u x).im)
    (Complex.continuous_im.comp u.continuous) _ fun x =>
      (Complex.abs_im_le_norm _).trans (u.norm_coe_le_norm x)

private theorem split_killed (Q : Set (Vec d)) (L : Vec d → PathLaw d) (t : ℝ)
    (u : Space d) (x : Vec d) :
    (killedAt Q L t u x).re = killed Q L t (re u) x ∧
    (killedAt Q L t u x).im = killed Q L t (im u) x := by
  have hi : IntegrableOn (fun w : ContinuousPath (Vec d) => u (w t.toNNReal))
      {w | ENNReal.ofReal t < ContinuousPath.exitTime Q w} (L x).toMeasure :=
    Integrable.of_bound (u.continuous.comp (ContinuousPath.continuous_eval t.toNNReal)).aestronglyMeasurable
      ‖u‖ (ae_of_all _ fun w => u.norm_coe_le_norm _)
  exact ⟨(integral_re hi).symm, (integral_im hi).symm⟩

private abbrev realPair (Q : Set (Vec d)) (L : Vec d → PathLaw d) (t : ℝ)
    (u v : Green.Space d) := ∫ x in Q, v x * killed Q L t u x

private theorem split_pair [IsFiniteMeasure (volume.restrict Q)]
    (hL : IsViscousPathFamily hg j ν L) (ho : IsOpen Q)
    (t : ℝ) (u v : Space d) :
    IntegrableOn (fun x => v x * killedAt Q L t u x) Q ∧
    (∫ x in Q, v x * killedAt Q L t u x) =
      ((realPair Q L t (re u) (re v) - realPair Q L t (im u) (im v) : ℝ) : ℂ) +
      ((realPair Q L t (im u) (re v) + realPair Q L t (re u) (im v) : ℝ) : ℂ) * Complex.I := by
  let A (p q : Green.Space d) (x : Vec d) := q x * killed Q L t p x
  have hi (p q) : Integrable (A p q) (volume.restrict Q) := Green.integrable_pair hL ho t p q
  let R := fun x => A (re u) (re v) x - A (im u) (im v) x
  let I := fun x => A (im u) (re v) x + A (re u) (im v) x
  have hr : Integrable R (volume.restrict Q) := (hi _ _).sub (hi _ _)
  have hi' : Integrable I (volume.restrict Q) := (hi _ _).add (hi _ _)
  have he : (fun x => v x * killedAt Q L t u x) =
      fun x => (R x : ℂ) + (I x : ℂ) * Complex.I := by
    funext x
    conv => lhs; rw [← Complex.re_add_im (v x * _)]
    rw [Complex.mul_re, Complex.mul_im, (split_killed Q L t u x).1, (split_killed Q L t u x).2]
    rfl
  rw [he]
  refine ⟨hr.ofReal.add (hi'.ofReal.mul_const _), ?_⟩
  rw [integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  · unfold R I
    rw [integral_sub (hi (re u) (re v)) (hi (im u) (im v)),
      integral_add (hi (im u) (re v)) (hi (re u) (im v))]
  · exact hr.ofReal
  · exact hi'.ofReal.mul_const _

private theorem bounded_space (hc : Continuous f) (z : Vec d) (r : ℝ)
    (hz : ∀ x ∉ openCube z r, f x = 0) : ∃ u : Space d, ⇑u = f := by
  obtain ⟨B,hB⟩ := (Green.compact_cube z r).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hc (max B 0) ?_, rfl⟩
  intro x
  by_cases hx : x ∈ openCube z r
  · exact (hB x (subset_closure hx)).trans (le_max_left _ _)
  rw [hz x hx, norm_zero]
  exact le_max_right _ _

/-- Killed duality on a complex test against any continuous potential
vanishing off the open cube. Neither argument is conjugated. -/
theorem adjoint (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : Ioi (0 : ℝ)) (hr : 0 < r) (s : ℝ) (hf : Continuous f)
    (hz : ∀ x ∉ openCube z r, f x = 0) (ht : smoothTest (openCube z r) g) :
    let Q := openCube z r
    let L := livePathLawFor hd hg j ν
    let M := livePathLawFor hd hg (Gauge.negateOmegaReg j) ν
    IntegrableOn (fun x => g x * killedAt Q L s f x) Q ∧
      (∫ x in Q, g x * killedAt Q L s f x) = ∫ x in Q, killedAt Q M s g x * f x := by
  obtain ⟨u, rfl⟩ := bounded_space hf z r hz
  obtain ⟨v, rfl⟩ := bounded_space ht.1.continuous z r
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (ht.2.2 h)))
  let Q := openCube z r
  let L := livePathLawFor hd hg j ν
  let M := livePathLawFor hd hg (Gauge.negateOmegaReg j) ν
  let := Green.finite_cube z r
  have ho := (viscousCube_domain z r).1
  obtain ⟨hi, he⟩ := split_pair (livePathLawFor_isViscousPathFamily hd hg j ν) ho s u v
  have he' := (split_pair (livePathLawFor_isViscousPathFamily hd hg (Gauge.negateOmegaReg j) ν)
    ho s v u).2
  have D (p q : Green.Space d) (hp : ∀ x ∉ Q, p x = 0) (hq : tsupport q ⊆ Q) :
      realPair Q L s p q = realPair Q M s q p := Green.duality hd hg j ν hr s p q hp hq
  have ur (x) (hx : x ∉ Q) : re u x = 0 := congrArg Complex.re (hz x hx)
  have ui (x) (hx : x ∉ Q) : im u x = 0 := congrArg Complex.im (hz x hx)
  have vr : tsupport (re v) ⊆ Q := (tsupport_comp_subset Complex.zero_re v).trans ht.2.2
  have vi : tsupport (im v) ⊆ Q := (tsupport_comp_subset Complex.zero_im v).trans ht.2.2
  refine ⟨hi, he.trans (Eq.trans ?_ (he'.symm.trans ?_))⟩
  · rw [D _ _ ur vr, D _ _ ui vi, D _ _ ui vr, D _ _ ur vi, add_comm (realPair _ _ _ _ _)]
  · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end

end SpontaneousStochasticity.PathResults.Pairing
