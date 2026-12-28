module

public import SpontaneousStochasticity.BlockExpansion.Variation.Cube
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # Weak equations for the frozen combination of basis potentials -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Algsuperdiff.Section4.Provider.ExcessDecay

variable {a : CoeffField d} {U V : Set (Vec d)} {f v : Vec d → ℝ}
  {g t F : Vec d → Vec d}

/-- Realize the designated versions of both the function and its gradient.
This permits pointwise Hölder estimates for the continuous version. -/
theorem exact_representative (h : Solves a U f g F) :
    ∃ u : H1Function U, u.toFun = f ∧ u.grad = g ∧ IsDivFormWeakSolutionOn a U u F := by
  obtain ⟨w, hw, hg, he⟩ := h
  have hd : HasWeakGradientOn U f g := by
    intro i φ hφ hk ht
    refine Eq.trans (integral_congr_ae ?_) ((w.hasWeakGradient i φ hφ hk ht).trans ?_)
    · filter_upwards [hw] with x hx
      rw [hx]
    · apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
  let u : H1Function U := ⟨f, g, w.memL2.ae_eq hw,
    fun i => (w.gradMemL2 i).ae_eq (hg.fun_comp (· i)), hd⟩
  refine ⟨u, rfl, rfl, fun φ => Eq.trans (integral_congr_ae ?_) (he φ)⟩
  filter_upwards [hg] with x hx
  rw [hx]

theorem restrict_solves (h : Solves a U f g F) (ho : IsOpen V) (hs : V ⊆ U) :
    Solves a V f g F := by
  obtain ⟨u, hu, hg, he⟩ := h
  exact ⟨u.restrict ho hs, hu.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)),
    hg.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl)),
    isDivFormWeakSolutionOn_restrict ho hs he⟩

theorem pinned_solves {ν : Set.Ioi (0 : ℝ)} {r : ℤ} {adj : Bool} {e : Vec d}
    {u : ShellSequence d → Vec d → ℝ} (h : Pinned hP ν r adj e u) (j : ℤ) :
    ∀ᵐ ω ∂P.toMeasure, Solves (coeff ν r adj ω) (cube 0 j) (u ω)
      (gradient hP ν r adj e ω) 0 := by
  let N : ℕ+ := ⟨j.toNat + 1, by omega⟩
  have hs : cube (0 : Vec d) j ⊆ triadicCube d N := by
    have hc := cube_mono (0 : Vec d) (show j ≤ ((N : ℕ) : ℤ) by dsimp [N]; omega)
    change cube (0 : Vec d) j ⊆ openCube 0 ((3 : ℝ)^(N : ℕ))
    simpa only [cube, zpow_natCast] using hc
  filter_upwards [h.2.2] with ω hω
  exact restrict_solves (hω.2.2 N) (cube_open _ _) hs

theorem solves_grad (h : Solves a U f g F) : MemVectorL2 U g := by
  obtain ⟨u, _, rfl, _⟩ := exact_representative h
  exact u.grad_memVectorL2

private theorem pairing_sub (A : Mat d) (x y z : Vec d) (c : ℝ) :
    vecDot (matVecMul A (x - c • y)) z =
      vecDot (matVecMul A x) z - c * vecDot (matVecMul A y) z := by
  have ht : matVecMul A (x - c • y) = matVecMul A x - c • matVecMul A y := by
    rw [← matVecMul_smul]
    exact Matrix.mulVec_sub _ _ _
  rw [ht]
  simp only [vecDot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

theorem subtract_harmonic {l L : ℝ} (ha : IsEllipticFieldOn l L U a)
    (hu : Solves a U f g F) (hv : Solves a U v t 0) (c : ℝ) :
    Solves a U (fun x => f x - c * v x) (fun x => g x - c • t x) F := by
  obtain ⟨u, rfl, rfl, he⟩ := exact_representative hu
  obtain ⟨w, rfl, rfl, hw⟩ := exact_representative hv
  refine ⟨u - c • w, by simp, by simp, ?_⟩
  intro φ
  have hi (z : H1Function U) : IntegrableOn
      (fun x => vecDot (matVecMul (a x) (z.grad x)) (φ.toH1Function.grad x)) U :=
    integrableOn_vecDot_of_memVectorL2
      (memVectorL2_matVecMul_of_isEllipticFieldOn ha z.grad_memVectorL2)
      φ.toH1Function.grad_memVectorL2
  simp only [H1Function.sub_grad, H1Function.smul_grad, pairing_sub]
  rw [integral_sub (hi u) ((hi w).const_mul c), integral_const_mul, he φ, hw φ]
  simp [vecDot]

variable (b : Expansion hP)

noncomputable abbrev axis (i : Fin d) := gradient hP b.ν b.m b.adj (basisVec i)

theorem axes_solve :
    ∀ᵐ ω ∂P.toMeasure, ∀ i, Solves (b.a ω) (b.Q 5) (b.basis i ω) (axis b i ω) 0 :=
  ae_all_iff.mpr fun i => pinned_solves (b.axes i) _

theorem elliptic (ω : ShellSequence d) :
    ∃ L, b.ν.1 ≤ L ∧ IsEllipticFieldOn b.ν.1 L (b.Q 5) (b.a ω) := by
  apply Fixed.exists_fixed_skew_elliptic_on_openCube b.ν (signedSkew b.m b.adj ω)
  · unfold signedSkew
    split
    · exact (Blocks.retainedShellSum b.m ∅ ∅ ω).continuous.neg
    · exact (Blocks.retainedShellSum b.m ∅ ∅ ω).continuous
  · intro x
    unfold signedSkew
    split
    · change Matrix.transpose (-_) = _
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg (Blocks.retainedShellSum_skew b.m ∅ ∅ ω x)
    · exact Blocks.retainedShellSum_skew b.m ∅ ∅ ω x

/-- Subtracting the old harmonic field with a sample-dependent fixed slope
leaves the right hand side of the equation unchanged. -/
theorem remainder_solves (hw : ∀ᵐ ω ∂P.toMeasure,
    Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω)) :
    ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.remainder ω)
      (b.remainderGrad ω) (b.load b.v ω) := by
  filter_upwards [hw, axes_solve b] with ω hω hax
  obtain ⟨L, _, ha⟩ := elliptic b ω
  let c := (b.q ω).toVec
  suffices ∀ s : Finset (Fin d), Solves (b.a ω) (b.Q 5)
      (fun x => b.w ω x - ∑ i ∈ s, c i * b.basis i ω x)
      (fun x => b.dw ω x - ∑ i ∈ s, c i • axis b i ω x) (b.load b.v ω) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, sub_zero] using hω
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, add_comm (c i * _) _, add_comm (c i • _) _, ← sub_sub]
    exact subtract_harmonic ha ih (hax i) (c i)

end SpontaneousStochasticity.BlockExpansion.Variation
