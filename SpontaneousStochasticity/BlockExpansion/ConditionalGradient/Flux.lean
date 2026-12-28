module

public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Operators
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Conditional flux identities for the lower cutoff -/

@[expose] public section
noncomputable section

namespace SpontaneousStochasticity.BlockExpansion.ConditionalGradient

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable (b : Expansion hP) {ζ : Vec d → ℝ}

lemma avg_congr {f g : ShellSequence d → HilbertVec d} (hP : ShellLaw d γ cstar P)
    (he : f =ᵐ[P.toMeasure] g) (ζ : Vec d → ℝ) (m : ℤ) :
    avg ζ m f =ᵐ[P.toMeasure] avg ζ m g := by
  filter_upwards [ae_ae_shellRealization_congr hP he] with ω h
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with y hy
  rw [hy]

lemma U_shift (ω : ShellSequence d) (x : Vec d) :
    shellRealization (U b) ω x = HilbertVec.ofVec (b.du ω x) := by
  rw [shellRealization, U_eq]
  rfl

lemma W_shift (ω : ShellSequence d) (x : Vec d) :
    shellRealization (W b) ω x = HilbertVec.ofVec (b.dw ω x) := by
  rw [shellRealization, W_eq]
  unfold Expansion.dw Expansion.dv Expansion.du gradient Interfaces.Common.blockGradientRealization
  simp only [Pi.sub_apply, add_sub_add_left_eq_sub]
  rfl

lemma H_shift (ω : ShellSequence d) (x : Vec d) :
    H b (ShellField.translateSequence x ω) = matToHilbertOperator d (b.H ω x) := by
  unfold H Expansion.H increment Blocks.normalizedUpperBlock
  have he := (inc b).2.2.2.1 x ω 0
  dsimp only at he
  rw [add_zero, he, zero_add]

lemma A_shift (ω : ShellSequence d) (x : Vec d) :
    A b (ShellField.translateSequence x ω) =
      matToHilbertOperator d (b.a ω x - scalarMatrix b.s) := by
  simp only [A, Expansion.a, coeff, signedSkew, Blocks.retainedShellSum_translate, zero_add]

lemma new_eq {g : ShellSequence d → Vec d → Vec d} {f : ShellSequence d → HilbertVec d}
    (he : ∀ ω x, shellRealization f ω x = HilbertVec.ofVec (g ω x)) :
    b.newFlux ζ g = avg ζ b.m (fun ω => H b ω (f ω)) := by
  funext ω
  apply integral_congr_ae
  filter_upwards with x
  change _ = _ • H b (ShellField.translateSequence x ω) (shellRealization f ω x)
  rw [H_shift, he, matToHilbertOperator_apply, HilbertVec.applyMat_apply, HilbertVec.toVec_ofVec]

lemma J_eq {g : ShellSequence d → Vec d → Vec d} {f : ShellSequence d → HilbertVec d}
    (he : ∀ ω x, shellRealization f ω x = HilbertVec.ofVec (g ω x)) :
    b.J ζ g = b.s⁻¹ • avg ζ b.m (fun ω => A b ω (f ω)) := by
  funext ω
  apply congrArg (b.s⁻¹ • ·)
  apply integral_congr_ae
  filter_upwards with x
  change _ = _ • A b (ShellField.translateSequence x ω) (shellRealization f ω x)
  rw [A_shift, he, matToHilbertOperator_apply, HilbertVec.applyMat_apply, HilbertVec.toVec_ofVec]

/-- Mollification preserves the vanishing conditional mean of the new coefficient
times the old gradient. -/
lemma new_cond (hζ : IsKernel ζ) (hs : stationaryGradientsStmt) :
    Integrable (b.newFlux ζ b.du) P.toMeasure ∧
    P.toMeasure[b.newFlux ζ b.du | old d b.m] =ᵐ[P.toMeasure] 0 := by
  rw [new_eq b (U_shift b)]
  have hi := prod_int (H_memLp b) (U_memLp b)
  refine ⟨(avg_int hP hζ b.m hi).integral_prod_left,
    (avg_cond hP hζ b.m hi).trans ((avg_congr hP (HU_cond b hs) ζ b.m).trans ?_)⟩
  filter_upwards with ω
  simp [avg, shellRealization]

lemma new_add (hζ : IsKernel ζ) :
    Integrable (b.newFlux ζ b.dw) P.toMeasure ∧
    b.newFlux ζ b.dv =ᵐ[P.toMeasure] b.newFlux ζ b.du + b.newFlux ζ b.dw := by
  have hv (ω : ShellSequence d) (x : Vec d) :
      shellRealization (U b + W b) ω x = HilbertVec.ofVec (b.dv ω x) := by
    change shellRealization (U b) ω x + shellRealization (W b) ω x = _
    rw [U_shift, W_shift]
    change HilbertVec.ofVec (b.du ω x + (b.dv ω x - b.du ω x)) = _
    rw [add_sub_cancel]
  rw [new_eq b (U_shift b), new_eq b (W_shift b), new_eq b hv]
  have hi := avg_int hP hζ b.m (prod_int (H_memLp b) (W_memLp b))
  have hj := avg_int hP hζ b.m (prod_int (H_memLp b) (U_memLp b))
  refine ⟨hi.integral_prod_left, ?_⟩
  filter_upwards [hj.prod_right_ae, hi.prod_right_ae] with ω hu hw
  simp only [Pi.add_apply, avg, shellRealization, map_add, smul_add]
  exact integral_add hu hw

variable {G : ShellGradientL2 P}

/-- The conditional flux error is the flux error of the conditional gradient.
Square integrability of both factors justifies pulling out the old coefficient. -/
lemma J_cond (hζ : IsKernel ζ) (hG : ⇑G =ᵐ[P.toMeasure] P.toMeasure[W b | old d b.m]) :
    Integrable (b.J ζ b.dw) P.toMeasure ∧
    P.toMeasure[b.J ζ b.dw | old d b.m] =ᵐ[P.toMeasure]
      b.J ζ (fun ω x => (shellRealization G ω x).toVec) := by
  rw [J_eq b (W_shift b), J_eq b (f := G) (fun _ _ => (HilbertVec.ofVec_toVec _).symm)]
  have hi := prod_int (A_memLp b) (W_memLp b)
  have hc : P.toMeasure[fun ω => A b ω (W b ω) | old d b.m] =ᵐ[P.toMeasure]
      fun ω => A b ω (G ω) := by
    refine (condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.id ℝ (Op d))
      (f := A b) (g := W b) (A_old b).aestronglyMeasurable hi
      ((W_memLp b).integrable one_le_two)).trans ?_
    filter_upwards [hG] with ω h
    exact congrArg (A b ω) h.symm
  refine ⟨(avg_int hP hζ b.m hi).integral_prod_left.smul _, (condExp_smul _ _ _).trans ?_⟩
  filter_upwards [(avg_cond hP hζ b.m hi).trans (avg_congr hP hc ζ b.m)] with ω h
  exact congrArg (b.s⁻¹ • ·) h

lemma smooth_cond (hζ : IsKernel ζ) (hG : ⇑G =ᵐ[P.toMeasure] P.toMeasure[W b | old d b.m]) :
    P.toMeasure[fun ω => smooth ζ b.m (b.dw ω) 0 | old d b.m] =ᵐ[P.toMeasure]
      fun ω => smooth ζ b.m (fun x => (shellRealization G ω x).toVec) 0 := by
  have he : (fun ω => smooth ζ b.m (b.dw ω) 0) = avg ζ b.m (W b) := by
    funext ω
    simp only [smooth, avg, W_shift]
  rw [he]
  exact (avg_cond hP hζ b.m ((W_memLp b).integrable one_le_two)).trans
    (avg_congr hP hG.symm ζ b.m)

open Compare
open scoped InnerProductSpace

lemma project_const (hP : ShellLaw d γ cstar P) (c : HilbertVec d) :
    comparisonProjection P (Lp.const 2 P.toMeasure c) = 0 := by
  change _ ∈ (comparisonProjection P).toLinearMap.ker
  rw [comparisonProjection, Submodule.ker_starProjection]
  intro V hV
  rw [real_inner_comm, L2.inner_def]
  have hi := (Lp.memLp V).integrable one_le_two
  rw [show (0 : ℝ) = ∫ ω, ⟪c, V ω⟫_ℝ ∂P.toMeasure by
    rw [integral_inner hi, integral_eq_zero_of_mem_shellPotentialSpace hP hV, inner_zero_right]]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := c)] with ω h
  exact congrArg (fun x => ⟪x, V ω⟫_ℝ) h

/-- Condition a negative projection identity and discard the constant part of
the conditioned input. -/
lemma project_cond (hP : ShellLaw d γ cstar P) (hr : stationaryRieszStmt) (hd : 2 ≤ d) (m : ℤ)
    {X Y X' Y' : ShellSequence d → HilbertVec d} (c : HilbertVec d) (hp : NegProjection P X Y)
    (hx : P.toMeasure[X | old d m] =ᵐ[P.toMeasure] X')
    (hy : P.toMeasure[Y | old d m] =ᵐ[P.toMeasure] fun ω => Y' ω + c) :
    NegProjection P X' Y' := by
  obtain ⟨F, hF, hX⟩ := hp
  obtain ⟨L, hL, hQ⟩ := ((hr d hd).1 γ cstar P hP).2.2.1
    ⟨old d m, old_le m⟩ (shift_old m) F
  refine ⟨L - Lp.const 2 P.toMeasure c, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub L (Lp.const 2 P.toMeasure c),
      Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := c),
      hL.trans ((condExp_congr_ae hF).trans hy)] with ω he hc hl
    simp only [he, Pi.sub_apply, hc, hl, Function.const, add_sub_cancel_right]
  · rw [map_sub, project_const hP, sub_zero]
    refine hx.symm.trans ((condExp_congr_ae (hX.trans (Lp.coeFn_neg _))).trans
      ((condExp_neg _ _).trans ?_))
    exact hQ.symm.neg.trans (Lp.coeFn_neg _).symm

lemma split_cond {J J' u v w q : ShellSequence d → HilbertVec d}
    {m : ℤ} (a : ℝ)
    (hj : Integrable J P.toMeasure) (hu : Integrable u P.toMeasure)
    (hw : Integrable w P.toMeasure) (hq : Integrable q P.toMeasure)
    (hv : v =ᵐ[P.toMeasure] u + w)
    (hJ : P.toMeasure[J | (old d m)] =ᵐ[P.toMeasure] J')
    (hU : P.toMeasure[u | (old d m)] =ᵐ[P.toMeasure] 0)
    (hQ : P.toMeasure[q | (old d m)] =ᵐ[P.toMeasure] fun _ => ∫ ω, q ω ∂P.toMeasure) :
    P.toMeasure[J + a • v | (old d m)] =ᵐ[P.toMeasure]
      fun ω => J' ω + a • P.toMeasure[w - q | (old d m)] ω + a • (∫ ω, q ω ∂P.toMeasure) := by
  refine (condExp_add hj (((hu.add hw).congr hv.symm).smul a) (old d m)).trans ?_
  filter_upwards [hJ, hU, hQ, condExp_smul (μ := P.toMeasure) a v (old d m),
    (condExp_congr_ae hv).trans (condExp_add hu hw (old d m)), condExp_sub hw hq (old d m)]
    with ω h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply, h₁, h₄, Pi.smul_apply, h₅, h₂, Pi.zero_apply, zero_add,
    h₆, Pi.sub_apply, h₃, smul_sub, add_assoc, sub_add_cancel]

end SpontaneousStochasticity.BlockExpansion.ConditionalGradient
