module

public import SpontaneousStochasticity.PathResults.Interfaces.Response
public import SpontaneousStochasticity.Sharp.Elliptic.Parameters
import SpontaneousStochasticity.PathResults.GreenVariation.Scales
import SpontaneousStochasticity.Gauss.Event
import SpontaneousStochasticity.Sharp.Elliptic.FlipLaw

/-! # A measurable comparison event for the terminal cube -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization MeasureTheory Set Gauss Viscous Sharp Sharp.Elliptic
open scoped ENNReal NNReal

variable {d : ℕ} {γ c A : ℝ}

variable {P : ProbabilityMeasure (ShellSequence d)}

private theorem amplitude_tail {B : ℝ} (hB : 0 < B) (hg : 0 < γ ∧ γ ≤ 1/32)
    {E : ShellSequence d → ℝ} (hE : amplitude P γ B E)
    (hqr : 10 * gaussianLogScale γ ≤ B⁻¹ * γ⁻¹ * (gaussianLogScale γ)⁻¹) :
    P.toMeasure {j | (Real.exp 1 * (2 * B * Real.sqrt 11)) * eta γ < E j} ≤
      ENNReal.ofReal (γ^4) := by
  let q := 10 * gaussianLogScale γ
  have hq : 1 ≤ q := by dsimp [q]; linarith [gaussianLogScale_ge_one γ]
  have hlog := Real.log_neg hg.1 (by linarith [hg.2])
  have hqr' : q ≤ B⁻¹ * γ⁻¹ * |Real.log γ|⁻¹ := by
    have hl : |Real.log γ| ≤ gaussianLogScale γ := by unfold gaussianLogScale; linarith
    exact hqr.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (abs_pos.mpr hlog.ne) hl)
      (mul_nonneg (by positivity) (inv_nonneg.mpr hg.1.le)))
  let b := 2 * B * Real.sqrt 11 * eta γ
  have hη := eta_pos hg.1
  have hb : 0 < b := by dsimp [b]; positivity
  have hmom : (∫⁻ j, ENNReal.ofReal (E j) ^ q ∂P.toMeasure) ^ q⁻¹ ≤ ENNReal.ofReal b := by
    refine (hE.2.2 q hq hqr').trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = B * ((Real.sqrt q + Real.sqrt |Real.log γ|) * Real.sqrt γ * |Real.log γ| ^ 3) := by ring
      _ ≤ B * (2 * errorScale γ q) :=
        mul_le_mul_of_nonneg_left (comparison_moment_bound hg.1 hq) hB.le
      _ = b := by dsimp [q, b]; rw [errorScale_ten γ hg.1]; ring
  have htail := gaussian_measure_error_gt P.toMeasure hE.2.1
    (mul_pos (Real.exp_pos 1) hb) (zero_lt_one.trans_le hq) hb.le hmom
  have hratio : b / (Real.exp 1 * b) = Real.exp (-1) := by
    rw [Real.exp_neg]; field_simp
  rw [hratio, ← Real.exp_mul] at htail
  rw [mul_assoc (Real.exp 1)]
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ Real.exp (4 * Real.log γ) := by
      apply Real.exp_le_exp.mpr
      dsimp [q, gaussianLogScale]
      rw [abs_of_neg hlog]
      linarith
    _ = _ := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hg.1]

/-- At moment order ten times the logarithmic scale, both the all-load
estimate and the Green bound hold outside one exceptional set. -/
theorem green_event (hgreen : greenCubeStmt) (d : ℕ) (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ (g : Ioc (0 : ℝ) (1/32)) (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32), γ ≤ g.1 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ c P)
      (m : ℤ) (ν : Ioi (0 : ℝ)),
      let s := (effectiveDiffusivity P hP m ν : ℝ)
      let Q := openCube (0 : Vec d) ((3 : ℝ)^m)
      ∃ U : Set (ShellSequence d), MeasurableSet U ∧ P.toMeasure Uᶜ ≤ ENNReal.ofReal (γ^4) ∧
      ∀ j : OmegaReg d γ, j.1 ∈ U →
        ∃ e : ℝ, 0 ≤ e ∧ e ≤ B * eta γ ∧
          loadComparison Q ν s (e * s⁻¹ * (3 : ℝ)^(3 * (m : ℝ) / 2)) (anchoredStream hg j) ∧
          ∀ a : ℝ, 0 < a → ∃ G, greenDifference Q ν a (anchoredStream hg j) G ∧
            greenNorm Q G ≤ ENNReal.ofReal ((C*e + |a - s| / a) * (3 : ℝ)^(2*m) / s) := by
  obtain ⟨C, hC, hcube⟩ := hgreen d hd
  obtain ⟨g, B, hB, h⟩ := hcube c hc
  obtain ⟨g', hsmall⟩ := logarithmic_threshold B 1 hB zero_lt_one
  let K := Real.exp 1 * (2 * B * Real.sqrt 11)
  refine ⟨⟨min g.1 g'.1, lt_min g.2.1 g'.2.1, (min_le_left _ _).trans g.2.2⟩, K, C,
    by dsimp [K]; positivity, hC, ?_⟩
  intro γ hg hγ P hP m ν s Q
  obtain ⟨E, hE, hest⟩ := h γ ⟨hg.1, hγ.trans (min_le_left _ _)⟩ P hP m ν
  obtain ⟨hpres, hae⟩ := hest 0 false
  have ht := amplitude_tail hB hg hE (hsmall γ hg.1 (hγ.trans (min_le_right _ _))).2.2.1
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  let A := {j | E j ≤ K * eta γ}
  have hAm : MeasurableSet A := measurableSet_le hE.2.1 measurable_const
  refine ⟨Nᶜ ∩ signedShift 0 false ⁻¹' A, hNm.compl.inter (hAm.preimage hpres.measurable), ?_, ?_⟩
  · rw [compl_inter, compl_compl, ← preimage_compl]
    refine (measure_union_le _ _).trans ?_
    rw [hN0, zero_add, hpres.measure_preimage hAm.compl.nullMeasurableSet]
    have he : Aᶜ = {j | K * eta γ < E j} := by ext; simp [A]
    rw [he]
    exact ht
  · intro j hj
    have hj₀ : j.1 ∉ N := hj.1
    have hgood := not_not.mp (fun hbad => hj₀ (hN hbad))
    obtain ⟨_, hload, hnorm⟩ := hgood
    exact ⟨_, hE.1 _, hj.2, hload, hnorm⟩

/-- Raising the amplitude preserves the simultaneous load comparison. -/
theorem load_mono {Q : Set (Vec d)} {ν s L L' : ℝ} {k : CoeffField d}
    (h : loadComparison Q ν s L k) (hle : L ≤ L') : loadComparison Q ν s L' k := by
  intro g K hK hh u v hu hv
  exact (h g K hK hh u v hu hv).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hle hK))

/-- The factor in the Green bound can be written using only the ratio
of the spreading diffusivity to the effective coefficient. -/
theorem green_factor (m : ℤ) {a s e C B L η : ℝ} (ha : 0 < a) (hs : 0 < s)
    (he : 0 ≤ e) (hC : 0 < C) (heb : e ≤ B * η) (hr : a / s ≤ 2)
    (hc : |a / s - 1| ≤ L * η) :
    (C*e + |a - s| / a) * (3 : ℝ)^(2*m) / s ≤
      (L + (2*C + 1)*B) * η * ((3 : ℝ)^m)^2 * a⁻¹ := by
  have hpow : (3 : ℝ)^(2*m) = ((3 : ℝ)^m)^2 := by
    rw [mul_comm, zpow_mul]
    norm_num
  have hratio : |a / s - 1| = |a - s| / s := by
    rw [div_sub_one hs.ne', abs_div, abs_of_pos hs]
  calc
    _ = (C * e * (a / s) + |a / s - 1|) * ((3 : ℝ)^m)^2 * a⁻¹ := by
      rw [hpow, hratio]
      field_simp
    _ ≤ (C * (B * η) * 2 + L * η) * ((3 : ℝ)^m)^2 * a⁻¹ := by
      have := he.trans heb
      gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [he.trans heb]

/-- Combine the two comparison events with the flipped regularity
event and the velocity bounds. -/
theorem joint_event (hP : ShellLaw d γ c P) {R : ℝ} (hR : 0 < R)
    {A U V : Set (ShellSequence d)} (hAm : MeasurableSet A) (hUm : MeasurableSet U)
    (hVm : MeasurableSet V) (ht : P.toMeasure Aᶜ ≤ ENNReal.ofReal (γ^4))
    (hUt : P.toMeasure Uᶜ ≤ ENNReal.ofReal (R * γ^4))
    (hVt : P.toMeasure Vᶜ ≤ ENNReal.ofReal ((17 : ℝ)^d * γ^4)) :
    let E := A ∩ flipZero ⁻¹' A ∩ flipZero ⁻¹' U ∩ V
    MeasurableSet E ∧ P.toMeasure Eᶜ ≤ ENNReal.ofReal ((2 + R + (17 : ℝ)^d) * γ^4) := by
  intro E
  have hflip := measurePreserving_flipZero hP
  refine ⟨((hAm.inter (hAm.preimage hflip.measurable)).inter
    (hUm.preimage hflip.measurable)).inter hVm, ?_⟩
  have heq : Eᶜ = Aᶜ ∪ flipZero ⁻¹' Aᶜ ∪ flipZero ⁻¹' Uᶜ ∪ Vᶜ := by
    ext j
    simp only [E, mem_compl_iff, mem_inter_iff, not_and_or, mem_preimage, mem_union]
  rw [heq]
  calc
    _ ≤ P.toMeasure Aᶜ + P.toMeasure (flipZero ⁻¹' Aᶜ) + P.toMeasure (flipZero ⁻¹' Uᶜ) +
        P.toMeasure Vᶜ := (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal (γ^4) + ENNReal.ofReal (γ^4) + ENNReal.ofReal (R * γ^4) +
        ENNReal.ofReal ((17 : ℝ)^d * γ^4) := by
      rw [hflip.measure_preimage hAm.compl.nullMeasurableSet,
        hflip.measure_preimage hUm.compl.nullMeasurableSet]
      exact add_le_add (add_le_add (add_le_add ht ht) hUt) hVt
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end SpontaneousStochasticity.PathResults.GreenVariation
