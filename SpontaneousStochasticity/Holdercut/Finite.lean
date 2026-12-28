module

public import SpontaneousStochasticity.Gridholder.Holder
public import Algsuperdiff.Section4.Support.Dirichlet
import Algsuperdiff.Section4.Provider.Regularity.StepSevenEndEmbedding

/-! # The finite-cutoff Hölder bound of Appendix B -/

public section

namespace SpontaneousStochasticity.Holdercut

open Homogenization MeasureTheory Set Real
open SpontaneousStochasticity.Classical SpontaneousStochasticity.Gridholder
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Regularity
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal

variable {d : ℕ}

/-- The Euclidean half-Hölder seminorm of the divergence datum in (B.6). -/
@[expose] noncomputable def holdercutDataSeminorm (Q : Set (Vec d))
    (g : Vec d → Vec d) : ℝ≥0∞ :=
  ⨆ x ∈ Q, ⨆ z ∈ Q, ⨆ _ : x ≠ z,
    ENNReal.ofReal (euclideanDist (g x) (g z) / euclideanDist x z ^ (1 / 2 : ℝ))

/-- The finite-field grid bound, including the additional boundary grids
for identically zero smooth datum. -/
@[expose] def HoldercutGridBound (m : ℤ) (y : Vec d) (nu s α : ℝ) (X : ℕ)
    (K : ℝ) (b : CoeffField d) : Prop :=
  let Q := openCube y (3 ^ m)
  ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
    ∀ (h u : H1Function Q), ContDiff ℝ (⊤ : ℕ∞) h.toFun →
    HasZeroTraceDifferenceOn Q u h →
    IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b x) Q u g →
    ∀ n : ℤ, n ≤ m - (X : ℤ) → ∀ z ∈ triadicLatticeAt y (3 ^ n), z ∈ Q →
      (z ∈ openCube y (3 ^ (m - 1)) ∨ h.toFun = 0) →
      ∀ k : ℤ, n ≤ k → k ≤ m →
        (3 : ℝ) ^ (-k) * normalizedCubeOscillation (truncatedOpenCube y z (3 ^ m) (3 ^ k))
          u.toFun ≤
        K * (3 : ℝ) ^ ((1 - α) * ((m : ℝ) - n) / 2) *
          ((3 : ℝ) ^ (-m) * normalizedCubeOscillation (truncatedOpenCube y z (3 ^ m) (3 ^ m))
            u.toFun + s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal)

/-- Read the defining grid inequality for a smooth datum and an allowed center. -/
theorem holdercut_grid_bound {m : ℤ} {y : Vec d} {nu s α K : ℝ} {X : ℕ}
    {b : CoeffField d} (hb : HoldercutGridBound m y nu s α X K b)
    {g : Vec d → Vec d} (hg : holdercutDataSeminorm (openCube y (3 ^ m)) g < ∞)
    {h u : H1Function (openCube y (3 ^ m))} (hsmooth : ContDiff ℝ (⊤ : ℕ∞) h.toFun)
    (htrace : HasZeroTraceDifferenceOn (openCube y (3 ^ m)) u h)
    (hu : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b x)
      (openCube y (3 ^ m)) u g)
    {n k : ℤ} (hn : n ≤ m - (X : ℤ)) {z : Vec d}
    (hz : z ∈ triadicLatticeAt y (3 ^ n)) (hzQ : z ∈ openCube y (3 ^ m))
    (hregion : z ∈ openCube y (3 ^ (m - 1)) ∨ h.toFun = 0) (hnk : n ≤ k) (hkm : k ≤ m) :
    (3 : ℝ) ^ (-k) * normalizedCubeOscillation (truncatedOpenCube y z (3 ^ m) (3 ^ k))
      u.toFun ≤
    K * (3 : ℝ) ^ ((1 - α) * ((m : ℝ) - n) / 2) *
      ((3 : ℝ) ^ (-m) * normalizedCubeOscillation (truncatedOpenCube y z (3 ^ m) (3 ^ m))
        u.toFun + s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) *
          (holdercutDataSeminorm (openCube y (3 ^ m)) g).toReal) :=
  hb g hg h u hsmooth htrace hu n hn z hz hzQ hregion k hnk hkm

private theorem outer_window_oscillation {y z : Vec d} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ openCube y r) {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict (openCube y r))) :
    normalizedCubeOscillation (truncatedOpenCube y z r r) u ≤
      sqrt ((2 : ℝ) ^ d) * normalizedCubeOscillation (openCube y r) u := by
  let Q := openCube y r
  let A := truncatedOpenCube y z r r
  have hAQ : A ⊆ Q := inter_subset_right
  have hAopen : IsOpen A := by
    change IsOpen (openCube z r ∩ openCube y r)
    rw [openCube_eq_supBall z hr, openCube_eq_supBall y hr]
    exact Metric.isOpen_ball.inter Metric.isOpen_ball
  have hlo := (truncatedOpenCube_volume_bounds hr le_rfl (subset_closure hz)).1
  have hvol : volume Q = ENNReal.ofReal (r ^ d) := volume_openCube_side y hr
  have hQfin : volume Q ≠ ∞ := hvol.trans_ne ENNReal.ofReal_ne_top
  have hAfin := ne_of_lt ((measure_mono hAQ).trans_lt (lt_top_iff_ne_top.mpr hQfin))
  have hApos := ENNReal.toReal_pos
    (ne_of_gt ((ENNReal.ofReal_pos.mpr (pow_pos (half_pos hr) d)).trans_le hlo)) hAfin
  have hQr : (volume Q).toReal = r ^ d := by
    rw [hvol, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hQpos : 0 < (volume Q).toReal := hQr.symm ▸ pow_pos hr _
  have hlo' := ENNReal.toReal_mono hAfin hlo
  rw [ENNReal.toReal_ofReal (pow_nonneg (half_pos hr).le _)] at hlo'
  have hratio : (volume Q).toReal / (volume A).toReal ≤ (2 : ℝ) ^ d := by
    apply (div_le_iff₀ hApos).2
    rw [hQr, show r ^ d = (2 : ℝ) ^ d * (r / 2) ^ d by rw [← mul_pow]; congr 1; ring]
    exact mul_le_mul_of_nonneg_left hlo' (by positivity)
  have huA := hu.mono_measure (Measure.restrict_mono hAQ le_rfl)
  let : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hAfin⟩
  let : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hQfin⟩
  have hdiff : MemLp (fun x => u x - volumeAverage Q u) 2 (volume.restrict Q) :=
    hu.sub (memLp_const _)
  have hc := normalizedL2On_sub_average_le_of_subset hAQ hAopen.measurableSet hApos hAfin
    hQpos (huA.integrable one_le_two) huA.integrable_sq hdiff.integrable_sq
  exact hc.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hratio) (normalizedL2On_nonneg _ _))

/-- The datum on the right of (B.7), shared at all finite cutoffs and in the limit. -/
@[expose] noncomputable def holdercutEstimateDatum (m : ℤ) (y : Vec d) (s : ℝ)
    (u : Vec d → ℝ) (g : Vec d → Vec d) : ℝ :=
  let Q := openCube y (3 ^ m)
  normalizedCubeOscillation Q u +
    s⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * (holdercutDataSeminorm Q g).toReal

/-- The finite-cutoff grid estimate supplies the oscillation hypothesis of
the grid-to-Hölder lemma with the same depth and datum. -/
theorem holdercut_grid_normalization {m : ℤ} {y : Vec d} {nu s α K : ℝ} {X : ℕ}
    {b : CoeffField d} (hs : 0 < s) (hK : 1 ≤ K)
    (hb : HoldercutGridBound m y nu s α X K b)
    {g : Vec d → Vec d} (hg : holdercutDataSeminorm (openCube y (3 ^ m)) g < ∞)
    {h u : H1Function (openCube y (3 ^ m))} (hsmooth : ContDiff ℝ (⊤ : ℕ∞) h.toFun)
    (htrace : HasZeroTraceDifferenceOn (openCube y (3 ^ m)) u h)
    (hu : IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b x)
      (openCube y (3 ^ m)) u g) {V : Set (Vec d)}
    (hV : V = openCube y (3 ^ (m - 1)) ∨
      (V = closure (openCube y (3 ^ m)) ∧ h.toFun = 0)) :
    GridOscillation m y V u.toFun α X
      ((2 : ℝ) ^ (1 + (d : ℝ) / 2) * K * holdercutEstimateDatum m y s u.toFun g) := by
  intro n hn z hz hzV hzQ k hnk hkm
  let A := normalizedCubeOscillation (openCube y (3 ^ m)) u.toFun
  let B := s⁻¹ * (3 : ℝ) ^ ((m : ℝ) / 2) *
    (holdercutDataSeminorm (openCube y (3 ^ m)) g).toReal
  let D := (2 : ℝ) ^ (1 + (d : ℝ) / 2)
  have hD : 1 ≤ D := one_le_rpow (by norm_num) (by positivity)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgrid := holdercut_grid_bound hb hg hsmooth htrace hu hn hz hzQ
    (hV.elim (fun hV' => Or.inl (hV' ▸ hzV)) (fun hV' => Or.inr hV'.2)) hnk hkm
  have hwindow := outer_window_oscillation (by positivity) hzQ u.memL2
  have hsqrt : sqrt ((2 : ℝ) ^ d) ≤ D := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hcmp : (3 : ℝ) ^ (-m) *
      normalizedCubeOscillation (truncatedOpenCube y z (3 ^ m) (3 ^ m)) u.toFun + B ≤
      D * ((3 : ℝ) ^ (-m) * A + B) := by
    rw [mul_add, mul_left_comm D]
    exact add_le_add (mul_le_mul_of_nonneg_left (hwindow.trans
      (mul_le_mul_of_nonneg_right hsqrt (normalizedL2On_nonneg _ _))) (by positivity))
      (le_mul_of_one_le_left hB hD)
  have hmul := mul_le_mul_of_nonneg_left
    (hgrid.trans (mul_le_mul_of_nonneg_left hcmp (by positivity : 0 ≤
      K * (3 : ℝ) ^ ((1 - α) * ((m : ℝ) - n) / 2)))) (by positivity : 0 ≤ (3 : ℝ) ^ k)
  rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul] at hmul
  refine hmul.trans_eq ?_
  have hB' : B = (3 : ℝ) ^ (-m) *
      (s⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) *
        (holdercutDataSeminorm (openCube y (3 ^ m)) g).toReal) := by
    dsimp [B]
    have hpow : (3 : ℝ) ^ (-m) * (3 : ℝ) ^ (3 * (m : ℝ) / 2) =
        (3 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [← rpow_intCast, Int.cast_neg, ← rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      ring
    rw [← hpow]
    ring
  rw [hB', ← mul_add]
  change (3 : ℝ) ^ k * (K * (3 : ℝ) ^ _ * (D * ((3 : ℝ) ^ (-m) *
      holdercutEstimateDatum m y s u.toFun g))) = _
  rw [← rpow_intCast (3 : ℝ) k, ← rpow_intCast (3 : ℝ) (-m), Int.cast_neg]
  rw [show (k : ℝ) - m + (1 - α) * ((m : ℝ) - n) / 2 =
    (k : ℝ) + ((-(m : ℝ)) + (1 - α) * ((m : ℝ) - n) / 2) by ring]
  rw [rpow_add (by norm_num : (0 : ℝ) < 3), rpow_add (by norm_num : (0 : ℝ) < 3) (-(m : ℝ))]
  ring

/-- Appendix B, Step 1, for a smooth boundary datum and a finite-cutoff grid bound. -/
theorem holdercut_finite (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (y : Vec d) (nu s α : ℝ), 0 < nu → 0 < s →
    α ∈ Ioo 0 1 → ∀ (X : ℕ) (K : ℝ), 1 ≤ K → ∀ b : CoeffField d,
    HoldercutGridBound m y nu s α X K b →
    ∀ (g : Vec d → Vec d), holdercutDataSeminorm (openCube y (3 ^ m)) g < ∞ →
    ∀ (h u : H1Function (openCube y (3 ^ m))), ContDiff ℝ (⊤ : ℕ∞) h.toFun →
    HasZeroTraceDifferenceOn (openCube y (3 ^ m)) u h →
    IsDivFormWeakSolutionOn (fun x => nu • (1 : Mat d) + b x) (openCube y (3 ^ m)) u g →
    ∀ V : Set (Vec d), (V = openCube y (3 ^ (m - 1)) ∨
      (V = closure (openCube y (3 ^ m)) ∧ h.toFun = 0)) →
    ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict (V ∩ openCube y (3 ^ m))] u.toFun ∧
      ContinuousOn v V ∧ ∀ x ∈ V, ∀ z ∈ V,
        (3 : ℝ) ^ (α * (m : ℝ)) * |v x - v z| ≤
          C * K * (3 : ℝ) ^ ((1 - α) * (X : ℝ) / 2) *
            holdercutEstimateDatum m y s u.toFun g * euclideanDist x z ^ α := by
  obtain ⟨C, hC, hreg⟩ := gridholder_regularity_step d
  let D : ℝ := (2 : ℝ) ^ (1 + (d : ℝ) / 2)
  refine ⟨C * D, by positivity, ?_⟩
  intro m y nu s α _ hs hα X K hK b hb g hg h u hsm ht hu V hV
  have hd : 0 ≤ holdercutEstimateDatum m y s u.toFun g :=
    add_nonneg (normalizedL2On_nonneg _ _) (by positivity)
  obtain ⟨v, hvae, hv, htwo⟩ := hreg m y V (hV.imp_right And.left) u.toFun u.memL2 α hα X
    (D * K * holdercutEstimateDatum m y s u.toFun g) (by positivity)
    (holdercut_grid_normalization hs hK hb hg hsm ht hu hV)
  exact ⟨v, hvae, hv, fun x hx z hz => (htwo x hx z hz).trans_eq (by ring)⟩

end SpontaneousStochasticity.Holdercut
