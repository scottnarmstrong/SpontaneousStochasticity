module

public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Average
import Mathlib.Probability.Independence.Integration

/-! # The expected contribution of the frozen slope -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

open ProbabilityTheory

variable {m h : ℤ} {ν : Set.Ioi (0 : ℝ)} {B : ℝ} {ψ : Vec d → ℝ}

noncomputable abbrev basisField (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ)
    (a : Bool) (i : Fin d) := gradient hP ν m a (basisVec i)

noncomputable abbrev axisPair (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ)
    (a : Bool) (ψ : Vec d → ℝ) (i j : Fin d) :=
  product m ν ψ (basisField hP ν m false i) (basisField hP ν m a j)

noncomputable def frozen (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ)
    (a : Bool) (ψ : Vec d → ℝ) (q : ShellGradientL2 P) (ω : ShellSequence d) :=
  ∑ i, ∑ j, ((q ω).toVec i * (q ω).toVec j) * axisPair hP ν m a ψ i j ω

def New (m h : ℤ) (q : ShellGradientL2 P) :=
  AEStronglyMeasurable[Shell.restrictionSigma (Set.Ioc m (m+h)) Set.univ] (⇑q) P.toMeasure

private lemma coord (q : ShellGradientL2 P) (i : Fin d) :
    MemLp (fun ω => (q ω).toVec i) 2 P.toMeasure := by
  have hc : Continuous (fun x : HilbertVec d => x.toVec i) :=
    (continuous_apply i).comp (HilbertVec.continuousLinearEquivVec d).continuous
  exact (Lp.memLp q).of_le (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable q))
    (Filter.Eventually.of_forall fun ω =>
      (norm_le_pi_norm (q ω).toVec i).trans (HilbertVec.norm_toVec_le_norm _))

private lemma factorize (hP : ShellLaw d γ c P) {q : ShellGradientL2 P} (hn : New m h q)
    (i j : Fin d) {f : ShellSequence d → ℝ}
    (ho : AEStronglyMeasurable[Shell.lowerSigma m Set.univ] f P.toMeasure)
    (hi : Integrable f P.toMeasure) :
    let X := fun ω => (q ω).toVec i * (q ω).toVec j
    Integrable (fun ω => X ω * f ω) P.toMeasure ∧
    (∫ ω, X ω * f ω ∂P.toMeasure) = (∫ ω, X ω ∂P.toMeasure) * ∫ ω, f ω ∂P.toMeasure := by
  intro X
  have hx : Integrable X P.toMeasure := (coord q i).integrable_mul (coord q j)
  have hc (i : Fin d) : Continuous (fun x : HilbertVec d => x.toVec i) :=
    (continuous_apply i).comp (HilbertVec.continuousLinearEquivVec d).continuous
  have hind : IndepFun X f P.toMeasure := by
    obtain ⟨Y,hy,hey⟩ := ((hc i).comp_aestronglyMeasurable hn).mul
      ((hc j).comp_aestronglyMeasurable hn)
    obtain ⟨F,hf,hef⟩ := ho
    have hdis : Disjoint (Set.Ioc m (m+h)) (Set.Iic m) :=
      Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hy hx.1
    have hh : IndepFun Y F P.toMeasure := indep_of_indep_of_le
      (Shell.indep_restrictionSigma_of_disjoint hP hdis Set.univ Set.univ)
      hy.measurable.comap_le hf.measurable.comap_le
    exact hh.congr hey.symm hef.symm
  exact ⟨hind.integrable_mul hx hi,
    hind.integral_mul_eq_mul_integral hx.aestronglyMeasurable hi.aestronglyMeasurable⟩

private lemma double_sum {X : Fin d → Fin d → ShellSequence d → ℝ}
    {M : Fin d → Fin d → ℝ}
    (h : ∀ i j, Integrable (X i j) P.toMeasure ∧ (∫ ω, X i j ω ∂P.toMeasure) = M i j) :
    Integrable (fun ω => ∑ i, ∑ j, X i j ω) P.toMeasure ∧
      (∫ ω, ∑ i, ∑ j, X i j ω ∂P.toMeasure) = ∑ i, ∑ j, M i j := by
  have hi (i : Fin d) : Integrable (fun ω => ∑ j, X i j ω) P.toMeasure :=
    integrable_finsetSum _ fun j _ => (h i j).1
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h i j).1]
  exact Finset.sum_congr rfl fun j _ => (h i j).2

private lemma trace_moment (q : ShellGradientL2 P) (t : ℝ) :
    (∑ i, ∑ j, (∫ ω, (q ω).toVec i * (q ω).toVec j ∂P.toMeasure) *
      (vecDot (basisVec i) (basisVec j) * t)) = ‖q‖ ^ 2 * t := by
  have hd (i : Fin d) :
      (∑ j, (∫ ω, (q ω).toVec i * (q ω).toVec j ∂P.toMeasure) *
        (vecDot (basisVec i) (basisVec j) * t)) =
      (∫ ω, (q ω).toVec i * (q ω).toVec i ∂P.toMeasure) * t := by
    rw [Finset.sum_eq_single i]
    · rw [vecDot_basisVec_left, basisVec, Pi.single_eq_same, one_mul]
    · intro j _ hj
      rw [vecDot_basisVec_left, basisVec, Pi.single_eq_of_ne hj.symm, zero_mul, mul_zero]
    · simp
  simp_rw [hd]
  rw [← Finset.sum_mul, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← integral_finsetSum (f := fun i ω => (q ω).toVec i * (q ω).toVec i) _ (fun i _ => (coord q i).integrable_mul (coord q i))]
  simp only [HilbertVec.inner_def, vecDot]

/-- Independence separates the old spatial matrix from the new slope.
Only the trace of the slope second moment remains. -/
lemma frozen_mean (hs : stationaryGradientsStmt) (hP : ShellLaw d γ c P)
    (ν : Set.Ioi (0 : ℝ)) (hp : Test m B ψ) (a : Bool) {e : Vec d}
    (he : Book.Ch02.vecNorm e = 1) {q : ShellGradientL2 P} (hn : New m h q) :
    Integrable (frozen hP ν m a ψ q) P.toMeasure ∧
      (∫ ω, frozen hP ν m a ψ q ω ∂P.toMeasure) =
        ‖q‖ ^ 2 * (ν.1 * ⟪full hP ν m false e, full hP ν m a e⟫_ℝ) := by
  rw [← trace_moment]
  apply double_sum (X := fun i j ω =>
    (q ω).toVec i * (q ω).toVec j * axisPair hP ν m a ψ i j ω)
  intro i j
  have hi : Integrable (axisPair hP ν m a ψ i j) P.toMeasure ∧
      (∫ ω, axisPair hP ν m a ψ i j ω ∂P.toMeasure) =
        ν.1 * ⟪full hP ν m false (basisVec i),full hP ν m a (basisVec j)⟫_ℝ :=
    average hP realizes_full realizes_full ν hp
  obtain ⟨hx,hf⟩ := factorize hP hn i j
    (old_product hs hP ν hp a (basisVec i) (basisVec j)) hi.1
  refine ⟨hx, hf.trans ?_⟩
  rw [hi.2, axis_inner hs hP ν m a he, mul_left_comm ν.1]

end SpontaneousStochasticity.BlockExpansion.PairingExpansion
