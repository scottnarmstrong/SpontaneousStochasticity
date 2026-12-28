module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.PathResults.GreenOperator.Complex
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The Green difference on the full complex L∞ space

The norm is taken on all essentially bounded loads, and the continuous
Dirichlet representatives realize its bound at every interior point.
-/

public section

namespace SpontaneousStochasticity.PathResults.GreenOperator

open Homogenization MeasureTheory Resolvent Set
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)} {ν a : ℝ} {k : CoeffField d}
variable {G H : Wave d → Wave d} {f g : Wave d}

private theorem exists_difference (s : ScalarTheory Q ν k) (t : ScalarTheory Q a 0) :
    ∃ G, greenDifference Q ν a k G := by
  classical
  have hex (f : Wave d) : ∃ w, MemLp f ∞ (volume.restrict Q) →
      ∃ u v, greenValue Q ν k f u ∧ greenValue Q a 0 f v ∧ w = u - v := by
    by_cases hf : MemLp f ∞ (volume.restrict Q)
    · obtain ⟨u, hu⟩ := s.complex hf
      obtain ⟨v, hv⟩ := t.complex hf
      exact ⟨u - v, fun _ => ⟨u, v, hu, hv, rfl⟩⟩
    · exact ⟨0, fun h => (hf h).elim⟩
  choose G hG using hex
  exact ⟨G, hG⟩

private theorem difference_regular (hG : greenDifference Q ν a k G)
    (hf : MemLp f ∞ (volume.restrict Q)) :
    Continuous (G f) ∧ ∀ x ∉ Q, G f x = 0 := by
  obtain ⟨u, v, hu, hv, h⟩ := hG f hf
  rw [h]
  exact ⟨(regular hu).1.sub (regular hv).1, fun x hx => by
    rw [Pi.sub_apply, (regular hu).2 _ hx, (regular hv).2 _ hx, sub_self]⟩

private theorem difference_unique (s : ScalarTheory Q ν k) (t : ScalarTheory Q a 0)
    (ho : IsOpen Q) (hG : greenDifference Q ν a k G) (hH : greenDifference Q ν a k H)
    (hf : MemLp f ∞ (volume.restrict Q)) (hg : MemLp g ∞ (volume.restrict Q))
    (he : f =ᵐ[volume.restrict Q] g) : G f = H g := by
  obtain ⟨u, v, hu, hv, h⟩ := hG f hf
  obtain ⟨u', v', hu', hv', h'⟩ := hH g hg
  rw [h, h', s.unique ho hu hu' he, t.unique ho hv hv' he]

private theorem difference_linear (s : ScalarTheory Q ν k) (t : ScalarTheory Q a 0)
    (ho : IsOpen Q) (hG : greenDifference Q ν a k G)
    (hf : MemLp f ∞ (volume.restrict Q)) (hg : MemLp g ∞ (volume.restrict Q))
    (c : ℂ) : G (f + c • g) = G f + c • G g := by
  obtain ⟨u, v, hu, hv, h⟩ := hG f hf
  obtain ⟨u', v', hu', hv', h'⟩ := hG g hg
  obtain ⟨w, y, hw, hy, he⟩ := hG _ (hf.add (hg.const_smul c))
  rw [he, s.linear ho hu hu' hw, t.linear ho hv hv' hy, h, h', smul_sub]
  abel

private theorem norm_finite (s : ScalarTheory Q ν k) (t : ScalarTheory Q a 0)
    (hQ : IsOpenBoundedConvexDomain Q) (hG : greenDifference Q ν a k G) :
    greenNorm Q G < ⊤ := by
  obtain ⟨B, hB⟩ := s.bounded hQ
  obtain ⟨C, hC⟩ := t.bounded hQ
  refine lt_of_le_of_lt (b := ENNReal.ofReal (B + C)) ?_ ENNReal.ofReal_lt_top
  unfold greenNorm
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun h => ?_
  have hb : ∀ᵐ x ∂volume.restrict Q, ‖f x‖ ≤ 1 := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict Q)] with x hx
    simpa only [toReal_enorm, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (hx.trans h)
  rw [eLpNorm_exponent_top (difference_regular hG hf).1.aestronglyMeasurable]
  obtain ⟨u, v, hu, hv, he⟩ := hG f hf
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hB f u hu hb, hC f v hv hb] with x hx hy
  rw [he, Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

private theorem unit_bound (ho : IsOpen Q) (hG : greenDifference Q ν a k G)
    (hf : MemLp f ∞ (volume.restrict Q)) (hb : eLpNorm f ∞ (volume.restrict Q) ≤ 1)
    {x : Vec d} (hx : x ∈ Q) : ‖G f x‖ₑ ≤ greenNorm Q G := by
  have h : eLpNorm (G f) ∞ (volume.restrict Q) ≤ greenNorm Q G :=
    le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hb le_rfl))
  have hc := (difference_regular hG hf).1.enorm
  have he : (fun y => min ‖G f y‖ₑ (greenNorm Q G)) =ᵐ[volume.restrict Q]
      fun y => ‖G f y‖ₑ := by
    filter_upwards [ae_le_eLpNormEssSup (f := G f) (μ := volume.restrict Q)] with y hy
    exact min_eq_left (hy.trans (eLpNormEssSup_le_eLpNorm_top.trans h))
  exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq he ho
    (hc.min continuous_const).continuousOn hc.continuousOn hx)

/-- Factor a bounded load, up to null sets, into its norm and a unit-ball load.
This includes the zero class even if its chosen function is nonzero. -/
private theorem normalize_load (hf : MemLp f ∞ (volume.restrict Q)) :
    ∃ (c : ℂ) (g : Wave d), ‖c‖ₑ = eLpNorm f ∞ (volume.restrict Q) ∧
      MemLp g ∞ (volume.restrict Q) ∧ eLpNorm g ∞ (volume.restrict Q) ≤ 1 ∧
      f =ᵐ[volume.restrict Q] c • g := by
  by_cases hz : eLpNorm f ∞ (volume.restrict Q) = 0
  · refine ⟨0, 0, by simp [hz], MemLp.zero, by simp, ?_⟩
    rw [zero_smul]
    exact (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp hz
  let c : ℂ := (eLpNorm f ∞ (volume.restrict Q)).toReal
  have he : ‖c‖ₑ = eLpNorm f ∞ (volume.restrict Q) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  have hc : c ≠ 0 := fun h => hz (by rw [← he, h, enorm_zero])
  refine ⟨c, c⁻¹ • f, he, hf.const_smul _, ?_, ?_⟩
  · rw [eLpNorm_const_smul, enorm_inv hc, he, ENNReal.inv_mul_cancel hz hf.eLpNorm_ne_top]
  · rw [smul_inv_smul₀ hc]

private theorem difference_smul (s : ScalarTheory Q ν k) (t : ScalarTheory Q a 0)
    (ho : IsOpen Q) (hG : greenDifference Q ν a k G)
    (hg : MemLp g ∞ (volume.restrict Q)) (c : ℂ) : G (c • g) = c • G g := by
  have hzero : G 0 = 0 := by
    have h := difference_linear s t ho hG hg hg (-1)
    simpa using h
  simpa only [zero_add, hzero] using difference_linear s t ho hG (f := 0) MemLp.zero hg c

private theorem pointwise (s : ScalarTheory Q ν k) (t : ScalarTheory Q a 0)
    (ho : IsOpen Q) (hG : greenDifference Q ν a k G)
    (hf : MemLp f ∞ (volume.restrict Q)) {x : Vec d} (hx : x ∈ Q) :
    ‖G f x‖ₑ ≤ greenNorm Q G * eLpNorm f ∞ (volume.restrict Q) := by
  obtain ⟨c, g, hc, hg, hb, he⟩ := normalize_load hf
  rw [difference_unique s t ho hG hG hf (hg.const_smul c) he, difference_smul s t ho hG hg c,
    Pi.smul_apply, smul_eq_mul, enorm_mul, mul_comm, hc]
  exact mul_le_mul_left (unit_bound ho hG hg hb hx) _

private theorem rotate (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  refine ⟨(‖z‖ : ℂ) / z, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]
  · rw [div_mul_cancel₀ _ hz, Complex.ofReal_re]

/-- Lemmas 9.1 and 9.2. At any given point the modulus of the complex
difference is the signed difference for a real load of no greater norm.
Thus a sharp bound for real loads carries over with the same constant. -/
theorem real_load_at (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (hν : 0 < ν) (ha : 0 < a) (hc : ContinuousOn k (closure (openCube z r)))
    (hs : ∀ y ∈ openCube z r, matTranspose (k y) = -k y)
    (hG : greenDifference (openCube z r) ν a k G)
    (hf : MemLp f ∞ (volume.restrict (openCube z r))) (x : Vec d) :
    ∃ g u v : Vec d → ℝ, MemLp g ∞ (volume.restrict (openCube z r)) ∧
      eLpNorm g ∞ (volume.restrict (openCube z r)) ≤ eLpNorm f ∞ (volume.restrict (openCube z r)) ∧
      represents (openCube z r) ν 0 k g u ∧ represents (openCube z r) a 0 0 g v ∧
      ‖G f x‖ = u x - v x := by
  obtain ⟨c, hn, he⟩ := rotate (G f x)
  have s := scalarTheory hd z hr hν hc hs
  have t := scalarTheory (k := 0) hd z hr ha continuousOn_const (by simp [matTranspose])
  have hsm := difference_smul s t (killed_openCube_domain z r).isOpen hG hf c
  obtain ⟨u, v, hu, hv, huv⟩ := hG _ (hf.const_smul c)
  let g := fun y => ((c • f) y).re
  have hg : MemLp g ∞ (volume.restrict (openCube z r)) :=
    Complex.reCLM.comp_memLp' (hf.const_smul c)
  refine ⟨g, _, _, hg, eLpNorm_mono hg.aestronglyMeasurable ?_, hu.1, hv.1, ?_⟩
  · intro y
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm ((c • f) y)).trans (by rw [Pi.smul_apply, norm_smul, hn, one_mul])
  · rw [← he]
    exact congrArg Complex.re (congrFun (hsm.symm.trans huv) x)

/-- Lemmas 9.1 and 9.2. The difference of the two Dirichlet Green operators
is well defined and complex linear on bounded loads, with its full essential
supremum operator norm controlling the value at every point of the cube. -/
theorem greenOperator : greenOperatorStmt := by
  intro d hd z r ν a hr hν ha Q k hk hs
  have hQ := killed_openCube_domain z r
  have s := scalarTheory hd z hr hν hk hs
  have t := scalarTheory (k := 0) hd z hr ha continuousOn_const (by simp [matTranspose])
  refine ⟨exists_difference s t, fun G hG => ⟨norm_finite s t hQ hG, fun f hf => ?_⟩⟩
  obtain ⟨hc, hz⟩ := difference_regular hG hf
  exact ⟨hc, hz, fun _ hx => pointwise s t hQ.isOpen hG hf hx,
    fun _ hH => difference_unique s t hQ.isOpen hG hH hf hf .rfl,
    fun _ hg => difference_linear s t hQ.isOpen hG hf hg⟩

end SpontaneousStochasticity.PathResults.GreenOperator

namespace SpontaneousStochasticity.PathResults

export GreenOperator (greenOperator)

end SpontaneousStochasticity.PathResults
