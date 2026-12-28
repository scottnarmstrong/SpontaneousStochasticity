module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HolderExponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OddNormalComponent
import SpontaneousStochasticity.CurrentResults.Angular.Fields
import SpontaneousStochasticity.Yaglom.Surface.Flux
import SpontaneousStochasticity.Yaglom.Sphere.Measure

/-! # Restriction and estimates for the separation fields -/

public section

namespace SpontaneousStochasticity.Deductions.Angular

open CurrentResults Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ}

local notation "E" => EVec d

theorem restrict_divergence {F : E → E} {B : E → ℝ} (h : AngularIdentity F B) (r₀ : PosReal) :
    HasWeakDivergence (r0 := r₀) (F ∘ Subtype.val) (B ∘ Subtype.val) := by
  intro φ
  have hm : MeasurableSet (SepBall d r₀) := Metric.isOpen_ball.measurableSet
  let a := fun y => B y * φ y
  let b := fun y => fderiv ℝ (⇑φ) y (F y)
  obtain ⟨ha, hb, hi⟩ := h.1 φ φ.contDiff φ.hasCompactSupport
  have ha₀ : ∀ x ∉ SepBall d r₀, a x = 0 := fun x hx =>
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)))
  have hb₀ : ∀ x ∉ SepBall d r₀, b x = 0 := by
    intro x hx
    dsimp only [b]
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), zero_apply]
  refine ⟨?_, ?_, ?_⟩
  · change Integrable (a ∘ Subtype.val) _
    rw [← (MeasurableEmbedding.subtype_coe hm).integrable_map_iff, map_comap_subtype_coe hm]
    exact ha.integrableOn
  · change Integrable (b ∘ Subtype.val) _
    rw [← (MeasurableEmbedding.subtype_coe hm).integrable_map_iff, map_comap_subtype_coe hm]
    exact hb.integrableOn
  · change (∫ y : SepBall d r₀, a y.1 ∂volume.comap Subtype.val) =
      -(∫ y : SepBall d r₀, b y.1 ∂volume.comap Subtype.val)
    rw [integral_subtype_comap hm, integral_subtype_comap hm,
      setIntegral_eq_integral_of_forall_compl_eq_zero ha₀,
      setIntegral_eq_integral_of_forall_compl_eq_zero hb₀]
    exact hi

private theorem power_on_interval {t R a b : ℝ} (ht : 0 < t) (hR : t ≤ R) (hba : b ≤ a) :
    t ^ a ≤ R ^ (a - b) * t ^ b := by
  calc
    t ^ a = t ^ (a - b) * t ^ b := by rw [← Real.rpow_add ht]; ring_nf
    _ ≤ R ^ (a - b) * t ^ b := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht.le hR (sub_nonneg.mpr hba)) (Real.rpow_nonneg ht.le _)

/-- The restriction to a bounded ball allows every smaller positive Hölder exponent. -/
theorem restrict_holder {F : E → E} {B : E → ℝ} {s C N β : ℝ}
    (h : AngularEstimate s C N F B) (hC : 0 ≤ C) (hN : 0 ≤ N) (r₀ : PosReal)
    (hβ : 0 < β) (hβs : β ≤ 2 * s - 1) :
    HolderExponent (r0 := r₀) (F ∘ Subtype.val) β ∧
      HolderExponent (r0 := r₀) (B ∘ Subtype.val) β := by
  let R := r₀.1 + r₀.1
  let M := C * N * R ^ (2 * s - 1 - β)
  have hR : 0 ≤ R := add_nonneg r₀.2.le r₀.2.le
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hC hN) (Real.rpow_nonneg hR _)
  have hxy (x y : SepBall d r₀) :
      ‖F x.1 - F y.1‖ + |B x.1 - B y.1| ≤ M * dist x y ^ β := by
    have hrx : dist x.1 0 < r₀.1 := x.2
    have hry : dist 0 y.1 < r₀.1 := by rw [dist_comm]; exact y.2
    have ht : dist x y ≤ R :=
      (dist_triangle x.1 0 y.1).trans (add_le_add hrx.le hry.le)
    by_cases he : x = y
    · simp [he, Real.zero_rpow hβ.ne']
    have hp := power_on_interval (dist_pos.mpr he) ht hβs
    have h' := h x.1 y.1
    rw [← dist_eq_norm] at h'
    refine h'.trans ?_
    change C * dist x y ^ (2 * s - 1) * N ≤ _
    calc
      _ ≤ C * (R ^ (2 * s - 1 - β) * dist x y ^ β) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC) hN
      _ = _ := by unfold M; ring
  exact ⟨⟨M, hM, fun x y => by
      change dist (F x.1) (F y.1) ≤ _
      rw [dist_eq_norm]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hxy x y)⟩,
    ⟨M, hM, fun x y => by
      change dist (B x.1) (B y.1) ≤ _
      rw [Real.dist_eq]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hxy x y)⟩⟩

private theorem mean_error (r : PosReal) {B : E → ℝ} {b : ℝ} (hB : IntegrableOn B (Metric.ball 0 r.1))
    (h : ∀ y ∈ Metric.ball (0 : E) r.1, |B y - B 0| ≤ b) :
    |ballMean r B - B 0| ≤ b := by
  let U := Metric.ball (0 : E) r.1
  let m := (volume : Measure E).real U
  have hfin : (volume : Measure E) U < ⊤ := measure_ball_lt_top
  have hp : 0 < m := Sphere.ball_volume_pos d r.2
  have hc : IntegrableOn (fun _ : E => B 0) U := integrableOn_const hfin.ne
  have he : ballMean r B - B 0 = m⁻¹ * ∫ y in U, (B y - B 0) := by
    have hconst : (∫ _ : E in U, B 0) = m * B 0 := by
      simp only [setIntegral_const, smul_eq_mul, m]
    change m⁻¹ * (∫ y in U, B y) - B 0 = _
    rw [integral_sub hB hc, hconst, mul_sub, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
  rw [he, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ m⁻¹ * (b * m) := by
      have hn := norm_setIntegral_le_of_norm_le_const (f := fun y => B y - B 0) hfin
        (fun y hy => by rw [Real.norm_eq_abs]; exact h y hy)
      rw [Real.norm_eq_abs] at hn
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hp.le)
    _ = b := by rw [mul_comm b m, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

/-- The angular identity gives the order-$2s$ error in the normal flux and
the factor of four in the odd longitudinal flux. -/
theorem restrict_sphere {F : E → E} {B : E → ℝ} {s C N : ℝ}
    (hs : 1 / 2 < s) (hC : 0 ≤ C) (hN : 0 ≤ N) (hest : AngularEstimate s C N F B)
    (hid : AngularIdentity F B) (r₀ : PosReal) (r : PosReal) (hr : r.1 < r₀.1) :
    let f := F ∘ (Subtype.val : SepBall d r₀ → E)
    Integrable (normalComponent hr f) (directionMeasure d) ∧
    Integrable (oddNormalComponent hr f) (directionMeasure d) ∧
    |sphereMean (normalComponent hr f) - (r.1 / (d : ℝ)) * B 0| ≤
      (C * N / (d : ℝ)) * r.1 ^ (2 * s) ∧
    |sphereMean (oddNormalComponent hr f) + (4 * r.1 / (d : ℝ)) * B 0| ≤
      4 * (C * N / (d : ℝ)) * r.1 ^ (2 * s) := by
  intro f
  have hnormal : normalComponent hr f = fun e => inner ℝ (F (r.1 • e.1)) e.1 := by
    funext e
    simp only [normalComponent, f, Function.comp_apply, vecDot, PiLp.inner_apply, Real.inner_apply]
  obtain ⟨hni, hbi, hflux⟩ := hid.2 r
  have hFc : Continuous f :=
    (CurrentResults.Angular.fields_continuous hs hest).1.comp continuous_subtype_val
  obtain ⟨_, hoi, hodd⟩ := sphereMean_oddNormalComponent hr f hFc
  have hp : 0 < 2 * s - 1 := by linarith
  have he := mean_error r hbi (b := C * r.1 ^ (2 * s - 1) * N) (fun y hy => by
    have hy' : ‖y‖ ≤ r.1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < r.1).le
    have h := (le_add_of_nonneg_left (norm_nonneg _)).trans (hest y 0)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hy' hp.le) hC) hN))
  have hrdiv : 0 ≤ r.1 / (d : ℝ) := div_nonneg r.2.le (Nat.cast_nonneg _)
  have hn : |sphereMean (normalComponent hr f) - (r.1 / (d : ℝ)) * B 0| ≤
      (C * N / (d : ℝ)) * r.1 ^ (2 * s) := by
    rw [hnormal, hflux, ← mul_sub, abs_mul, abs_of_nonneg hrdiv]
    refine (mul_le_mul_of_nonneg_left he hrdiv).trans_eq ?_
    have hpowers : r.1 ^ (2 * s) = r.1 ^ (2 * s - 1) * r.1 := by
      calc
        _ = r.1 ^ ((2 * s - 1) + 1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add r.2, Real.rpow_one]
    rw [hpowers]
    ring
  refine ⟨hnormal.symm ▸ hni, hoi, hn, ?_⟩
  rw [hodd, show -4 * sphereMean (normalComponent hr f) + (4 * r.1 / (d : ℝ)) * B 0 =
    -4 * (sphereMean (normalComponent hr f) - (r.1 / (d : ℝ)) * B 0) by ring, abs_mul]
  simpa only [abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num), mul_assoc] using
    (mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ 4 by norm_num))

/-- A fixed upper radius converts a power estimate to any smaller exponent. -/
theorem radius_power (r r₀ : PosReal) (hr : r.1 < r₀.1) {a b : ℝ} (hba : b ≤ a) :
    r.1 ^ a ≤ r₀.1 ^ (a - b) * r.1 ^ b :=
  power_on_interval r.2 hr.le hba

end SpontaneousStochasticity.Deductions.Angular
