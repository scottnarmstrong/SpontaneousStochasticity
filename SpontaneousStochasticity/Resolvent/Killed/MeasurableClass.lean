module

public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.Killed.MeasurableVariational
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the sample Sobolev class

For fixed trial and test functions, a jointly measurable coefficient makes
the variational residual measurable by integration. Countable tests then
give a measurable class-valued solution, with the scalar load as a parameter.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open ZeroTraceSobolev
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {d : ℕ}

noncomputable instance killedScalarL2MeasurableSpace (Q : Set (Vec d)) :
    MeasurableSpace (ScalarL2 Q) := borel _

instance killedScalarL2BorelSpace (Q : Set (Vec d)) : BorelSpace (ScalarL2 Q) := ⟨rfl⟩

noncomputable instance killedHilbertVectorL2MeasurableSpace (Q : Set (Vec d)) :
    MeasurableSpace (HilbertVectorL2 Q) := borel _

instance killedHilbertVectorL2BorelSpace (Q : Set (Vec d)) : BorelSpace (HilbertVectorL2 Q) :=
  ⟨rfl⟩

noncomputable instance killedSobolevMeasurableSpace (Q : Set (Vec d)) :
    MeasurableSpace (ZeroTraceSobolev Q) := borel _

instance killedSobolevBorelSpace (Q : Set (Vec d)) : BorelSpace (ZeroTraceSobolev Q) := ⟨rfl⟩

variable {gamma : ℝ} {Q : Set (Vec d)} {lam : ℝ}

private theorem killed_measurable_pairing {P : Type*} [MeasurableSpace P]
    {a : P → CoeffField d} (ha : Measurable (Function.uncurry a))
    (u v : ZeroTraceSobolev Q) :
    Measurable (fun p => coefficientPairing (a p) Q (gradient u) (gradient v)) := by
  let G := hilbertVectorL2ToVectorL2 (gradient u)
  let H := hilbertVectorL2ToVectorL2 (gradient v)
  let g := (Lp.aestronglyMeasurable G).mk G
  let h := (Lp.aestronglyMeasurable H).mk H
  have hg : Measurable g := (Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable
  have hh : Measurable h := (Lp.aestronglyMeasurable H).stronglyMeasurable_mk.measurable
  have hi : Measurable (fun p : P × Vec d => vecDot (matVecMul (a p.1 p.2) (g p.2)) (h p.2)) := by
    simp only [vecDot, matVecMul]
    refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ?_
    · refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
      · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ha)
      · exact (measurable_pi_apply j).comp (hg.comp measurable_snd)
    · exact (measurable_pi_apply i).comp (hh.comp measurable_snd)
  have he (p : P) : coefficientPairing (a p) Q (gradient u) (gradient v) =
      ∫ x in Q, vecDot (matVecMul (a p x) (g x)) (h x) := by
    apply integral_congr_ae
    filter_upwards [(Lp.aestronglyMeasurable G).ae_eq_mk, (Lp.aestronglyMeasurable H).ae_eq_mk]
      with x hx hy
    change vecDot (matVecMul (a p x) (G x)) (H x) = _
    rw [hx, hy]
  simp_rw [he]
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Q)).measurable

private theorem killed_measurable_class [NeZero d] {P : Type*} [MeasurableSpace P]
    (hQ : IsOpenBoundedConvexDomain Q) (hlam : 0 ≤ lam)
    {a : P → CoeffField d} (ha : Measurable (Function.uncurry a))
    (hell : ∀ p : P, ∃ l L, 0 < l ∧ IsEllipticFieldOn l L Q (a p))
    {f : P → ScalarL2 Q} (hf : Measurable f) {u : P → ZeroTraceSobolev Q}
    (hu : ∀ p, IsAlphaShiftedWeakSolution (a p) Q lam (f p) (u p)) : Measurable u := by
  let R (p : P) (z v : ZeroTraceSobolev Q) :=
    lam * inner ℝ (toL2 z) (toL2 v) + coefficientPairing (a p) Q (gradient z) (gradient v) -
      inner ℝ (f p) (toL2 v)
  apply killed_measurable_variational (R := R)
  · intro z v
    exact (measurable_const.add (killed_measurable_pairing ha z v)).sub
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hf.prodMk measurable_const))
  · intro p
    obtain ⟨l, L, hl, hE⟩ := hell p
    refine ⟨shiftedBilin hE lam, killed_shiftedBilin_coercive hQ hl hlam hE, ?_⟩
    intro z v
    rw [map_sub, sub_apply, shiftedBilin_apply, shiftedBilin_apply, hu p v]

/-- The anchored matrix field is jointly measurable in the sample and position. -/
theorem killed_anchoredStream_measurable (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) :
    Measurable (fun p : OmegaReg d gamma × Vec d => anchoredStream hgamma p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun x (s : OmegaReg d gamma) => anchoredStream hgamma s x i j)
    (fun s => (continuous_apply j).comp
      ((continuous_apply i).comp (killed_anchoredStream_continuous hgamma s)))
    (fun x => (measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (killed_anchoredStream_measurable_eval hgamma x)))
  exact h.comp measurable_swap

/-- The sample resolvent is jointly measurable into the Sobolev carrier in
the sample, the positive viscosity, and the scalar L² load. -/
theorem killedResolvent_measurable [NeZero d] (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (z : Vec d) (r : ℝ) (hlam : 0 ≤ lam) :
    Measurable (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r) =>
      killedResolvent hgamma p.1 z r p.2.1.property hlam p.2.2) := by
  let P := OmegaReg d gamma × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r)
  let a (p : P) (x : Vec d) := (p.2.1 : ℝ) • (1 : Mat d) + anchoredStream hgamma p.1 x
  have ha : Measurable (Function.uncurry a) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    have hnu : Measurable (fun p : P × Vec d => (p.1.2.1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hj : Measurable (fun p : P × Vec d => p.1.1) := measurable_fst.comp measurable_fst
    have hk := (killed_anchoredStream_measurable hgamma).comp (hj.prodMk measurable_snd)
    have hentry := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hk)
    convert (hnu.mul_const ((1 : Mat d) i j)).add hentry using 1
    funext p
    simp only [a, Function.uncurry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.add_apply, Function.comp_apply]
    rfl
  have hell (p : P) : ∃ l L, 0 < l ∧ IsEllipticFieldOn l L (openCube z r) (a p) := by
    obtain ⟨L, hL⟩ := killed_exists_viscous_ellipticity (killed_openCube_domain z r)
      p.2.1.property (killed_anchoredStream_skew hgamma p.1)
      (killed_anchoredStream_continuous hgamma p.1).continuousOn
    exact ⟨p.2.1, L, p.2.1.property, hL⟩
  exact killed_measurable_class (killed_openCube_domain z r) hlam ha hell
    (measurable_snd.comp measurable_snd) fun p =>
      (killedResolvent_weak_iff hgamma p.1 z r p.2.1.property hlam p.2.2 _).2 rfl

end SpontaneousStochasticity.Resolvent
