module

public import SpontaneousStochasticity.PathResults.Interfaces.Cubes
import SpontaneousStochasticity.PathResults.GreenCube.Scalar
import SpontaneousStochasticity.PathResults.GreenCube.Translation
import SpontaneousStochasticity.ABKHomogenization.Homogenization
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # Green operators on translated triadic cubes -/

public section

namespace SpontaneousStochasticity.PathResults.GreenCube

open Homogenization MeasureTheory Set
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

private theorem unit_bound {Q : Set (Vec d)} {f : Wave d}
    (hf : MemLp f ∞ (volume.restrict Q)) (hb : eLpNorm f ∞ (volume.restrict Q) ≤ 1) :
    ∀ᵐ x ∂volume.restrict Q, ‖f x‖ ≤ 1 := by
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hb
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict Q)] with x hx
  simpa only [toReal_enorm, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (hx.trans hb)

/-- The comparison on divergence loads controls the entire complex unit ball,
uniformly in the positive reference diffusivity. -/
theorem operator_comparison (hop : greenOperatorStmt) (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m : ℤ) (ν σ E : ℝ) (k : CoeffField d),
      0 < ν → 0 < σ → 0 ≤ E →
      let Q := openCube z ((3 : ℝ) ^ m)
      ContinuousOn k (closure Q) → (∀ x ∈ Q, matTranspose (k x) = -k x) →
      loadComparison Q ν σ (E * σ⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2)) k →
      ∀ a : ℝ, 0 < a → ∃ G, greenDifference Q ν a k G ∧
        greenNorm Q G ≤ ENNReal.ofReal ((C * E + |a - σ| / a) * (3 : ℝ) ^ (2*m) / σ) := by
  obtain ⟨C, hC, hscalar⟩ := scalar_comparison d hd
  refine ⟨2 * C, by positivity, ?_⟩
  intro z m ν σ E k hν hσ hE Q hk hs hload a ha
  obtain ⟨⟨G, hG⟩, hspec⟩ := hop d hd z (3 ^ m) ν a (by positivity) hν ha k hk hs
  refine ⟨G, hG, ?_⟩
  unfold greenNorm
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hb => ?_
  have hcont := ((hspec G hG).2 f hf).1
  rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  obtain ⟨u, v, hu, hv, he⟩ := hG f hf
  have hb' := unit_bound hf hb
  have h := hscalar z m ν σ a E k hσ ha hE hload
  have hre := h _ _ _ (Complex.reCLM.comp_memLp' hf)
    (hb'.mono fun _ hx => (Complex.abs_re_le_norm _).trans hx) hu.1 hv.1
  have him := h _ _ _ (Complex.imCLM.comp_memLp' hf)
    (hb'.mono fun _ hx => (Complex.abs_im_le_norm _).trans hx) hu.2 hv.2
  filter_upwards [hre, him] with x hx hy
  rw [he, Pi.sub_apply]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  refine (add_le_add hx hy).trans_eq ?_
  rw [two_mul m, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
  ring

private theorem remove_weight {m : ℤ} {E σ K : ℝ} {N : ℝ≥0∞}
    (h : ENNReal.ofReal ((3 : ℝ) ^ (-(m : ℝ))) * N ≤
      ENNReal.ofReal (E * σ⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * K)) :
    N ≤ ENNReal.ofReal (E * σ⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * K) := by
  have hp : 0 < (3 : ℝ) ^ (m : ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left h (zero_le (a := ENNReal.ofReal ((3 : ℝ) ^ (m : ℝ))))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, Real.rpow_neg (by norm_num),
    mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hp.le] at hh
  refine hh.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [show 3 * (m : ℝ) / 2 = (m : ℝ) + m / 2 by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  ring

private theorem signed_regular {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32)
    (j : OmegaReg d γ) (neg : Bool) :
    let b := if neg then -anchoredStream hg j else anchoredStream hg j
    Continuous b ∧ ∀ x, matTranspose (b x) = -b x := by
  have hc := Resolvent.killed_anchoredStream_continuous hg j
  have hs := Resolvent.killed_anchoredStream_skew hg j
  cases neg
  · exact ⟨hc, hs⟩
  · refine ⟨hc.neg, fun x => ?_⟩
    change (-(anchoredStream hg j x)).transpose = - -anchoredStream hg j x
    rw [Matrix.transpose_neg]
    exact congrArg Neg.neg (hs x)

/-- Lemma 9.2. A single measurable amplitude controls the load comparison
and the full Green operator difference at every fixed signed translation.
The almost sure event for that translation works for all positive references. -/
theorem greenCube (hop : greenOperatorStmt) : greenCubeStmt := by
  intro d hd
  obtain ⟨C, hC, hbound⟩ := operator_comparison hop d hd
  refine ⟨C, hC, ?_⟩
  intro cstar hc
  obtain ⟨g, B, hg0, hg32, hB, hhom⟩ :=
    ABKHomogenization.homogenization_at_every_scale d cstar hc
  refine ⟨⟨g, hg0, hg32⟩, B, hB, ?_⟩
  intro γ hγ P hP m ν
  have hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans hg32⟩
  obtain ⟨_, _, E, hE, hmeas, hmom, hae⟩ := hhom γ hg hγ.2 P hP m ν
  refine ⟨E, ⟨hE, hmeas, hmom⟩, ?_⟩
  unfold greenEstimates
  intro σ z neg
  have hshift := signedShift_preserves hP z neg
  refine ⟨hshift, ?_⟩
  filter_upwards [hae, hshift.quasiMeasurePreserving.ae hae] with j hj ht
  obtain ⟨hj, _⟩ := hj
  obtain ⟨ht, hcmp⟩ := ht
  refine ⟨hj, ?_⟩
  intro Q k b e
  have hl : loadComparison Q ν σ (e * σ⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2)) b := by
    apply load_signedShift hg z neg ⟨j, hj⟩ ht
    intro f K hK hf u v hu hv
    exact remove_weight (hcmp f K hK hf u v hu hv)
  obtain ⟨hb, hsk⟩ := signed_regular hg ⟨j, hj⟩ neg
  exact ⟨hl, hbound z m ν σ e b ν.2 (effectiveDiffusivity P hP m ν).2
    (hE _) hb.continuousOn (fun x _ => hsk x) hl⟩

end SpontaneousStochasticity.PathResults.GreenCube

namespace SpontaneousStochasticity.PathResults

export GreenCube (greenCube)

end SpontaneousStochasticity.PathResults
