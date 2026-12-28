module

public import SpontaneousStochasticity.PathResults.GreenVariation.Boundary
public import SpontaneousStochasticity.Sharp.Elliptic.Regularity
import SpontaneousStochasticity.PathResults.GreenVariation.Potential
import SpontaneousStochasticity.Sharp.Elliptic.Variation
import SpontaneousStochasticity.PathResults.GreenVariation.Pairing
import SpontaneousStochasticity.Sharp.Elliptic.Pairing
import SpontaneousStochasticity.Sharp.Elliptic.ShellBounds
import SpontaneousStochasticity.Viscous.Exist.Representative

/-! # The real first variation of a Dirichlet Green pairing -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set Viscous Sharp Sharp.Elliptic
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- Deterministic estimates used for a single shell flip. The same small
number bounds the amplitude, the relative coefficient error and the
normalized Green error. -/
structure Bounds {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) (j : regularPair d γ)
    (m : ℤ) (ν : Ioi (0 : ℝ)) (s a R T δ : ℝ) : Prop where
  pos : 0 < a
  coeff : 0 < s
  ratio : a / s ≤ 2
  close : |a / s - 1| ≤ δ
  nonneg : 0 ≤ T
  side : 1 ≤ (3 : ℝ)^m
  small : δ * ((3 : ℝ)^m)^2 ≤ 1
  regular : regularityAt hg ⟨flipZero j.1, j.2.2⟩ m ν s R
  load : loadComparison (openCube 0 ((3 : ℝ)^m)) ν s
    (δ * s⁻¹ * (3 : ℝ)^(3 * (m : ℝ) / 2)) (anchoredStream hg ⟨j.1, j.2.1⟩)
  speed : ∀ x ∈ openCube 0 ((3 : ℝ)^m), ‖drift j.1 x‖ ≤ T
  lip : ∀ x ∈ openCube 0 ((3 : ℝ)^m), ∀ y ∈ openCube 0 ((3 : ℝ)^m),
    ‖drift j.1 x - drift j.1 y‖ ≤ T * ‖x - y‖

private theorem combine (m : ℤ) {a s H T δ I J D : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hr : a / s ≤ 2) (hc : |a / s - 1| ≤ δ)
    (hl : 1 ≤ (3 : ℝ)^m)
    (hI : |I - 2 * s⁻¹ * J| ≤ δ * s⁻¹ * (3 : ℝ)^(3 * (m : ℝ) / 2) *
      (2 * Real.sqrt d * T * a⁻¹ * (H + 2) * (3 : ℝ)^(3 * (m : ℝ) / 2)) * ((3 : ℝ)^m)^d)
    (hJ : |J - a⁻¹ * D| ≤ δ * ((3 : ℝ)^m)^2 * a⁻¹ * T * ((3 : ℝ)^m)^d)
    (hD : |D| ≤ T * ((3 : ℝ)^m)^d) :
    |a^2 * I - 2 * D| ≤ (4 * Real.sqrt d * (H + 2) + 6) * T * δ * ((3 : ℝ)^m)^(d+3) := by
  let l := (3 : ℝ)^m
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hδ := (abs_nonneg _).trans hc
  have hpow : ((3 : ℝ)^(3 * (m : ℝ) / 2))^2 = l^3 := by
    dsimp [l]
    rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    norm_num
    ring
  have h₁ : |a^2 * (I - 2 * s⁻¹ * J)| ≤
      4 * Real.sqrt d * (H + 2) * T * δ * l^(d+3) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hI (sq_nonneg a)).trans ?_
    calc
      _ = a / s * (2 * Real.sqrt d * (H + 2) * T * δ * l^(d+3)) := by
        rw [pow_add, ← hpow]
        dsimp [l]
        field_simp
      _ ≤ 2 * (2 * Real.sqrt d * (H + 2) * T * δ * l^(d+3)) := by gcongr
      _ = _ := by ring
  have h₂ : |2 * (a / s) * a * (J - a⁻¹ * D)| ≤ 4 * T * δ * l^(d+3) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (a / s) * a)]
    calc
      _ ≤ 2 * 2 * a * (δ * l^3 * a⁻¹ * T * l^d) := by
        apply mul_le_mul _ (hJ.trans ?_) (abs_nonneg _) (by positivity)
        · gcongr
        · have hp : l^2 ≤ l^3 := pow_le_pow_right₀ hl (by decide)
          gcongr
      _ = _ := by rw [pow_add]; field_simp; ring
  have h₃ : |2 * (a / s - 1) * D| ≤ 2 * T * δ * l^(d+3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hp : l^d ≤ l^(d+3) := pow_le_pow_right₀ hl (by omega)
    calc
      _ ≤ 2 * δ * (T * l^(d+3)) := mul_le_mul (by gcongr) (hD.trans (by gcongr))
        (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ = |a^2 * (I - 2 * s⁻¹ * J) + 2 * (a / s) * a * (J - a⁻¹ * D) +
        2 * (a / s - 1) * D| := by congr 1; field_simp; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by dsimp [l]; ring

private theorem drift_test {l T a δ : ℝ} (hl : 0 < l)
    (j : ShellSequence d) (hb : ∀ x ∈ openCube 0 l, ‖drift j x‖ ≤ T)
    {f g p : Vec d → ℝ} (hf : Test (openCube 0 l) f) (hg : Test (openCube 0 l) g)
    (hp : Continuous p) (herr : ∀ x ∈ openCube 0 l,
      |p x - -a⁻¹ * f x| ≤ δ * l^2 * a⁻¹) :
    let Q := openCube (0 : Vec d) l
    let J := ∫ x in Q, p x * fderiv ℝ g x (drift j x)
    let D := ∫ x in Q, g x * fderiv ℝ f x (drift j x)
    |J - a⁻¹ * D| ≤ δ * l^2 * a⁻¹ * T * l^d ∧ |D| ≤ T * l^d := by
  intro Q J D
  have hQ := viscousCube_domain (0 : Vec d) l
  have hcont := (hg.smooth.continuous_fderiv (by simp)).clm_apply (continuous_drift j)
  constructor
  · have hmain : a⁻¹ * D = ∫ x in Q, -a⁻¹ * f x * fderiv ℝ g x (drift j x) := by
      dsimp only [D, Q]
      simp_rw [mul_assoc, integral_const_mul]
      rw [drift_skew j hl hf hg]
      ring
    dsimp only [J]
    have hi : IntegrableOn (fun x => p x * fderiv ℝ g x (drift j x)) Q :=
      cube_integrable (hp.mul hcont)
    have hi' : IntegrableOn (fun x => -a⁻¹ * f x * fderiv ℝ g x (drift j x)) Q :=
      cube_integrable ((continuous_const.mul hf.smooth.continuous).mul hcont)
    rw [hmain, ← integral_sub hi hi']
    apply abs_integral_cube_le hl
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (herr x hx) ((hg.deriv x hx _).trans (hb x hx)) (abs_nonneg _)
      ((abs_nonneg _).trans (herr x hx))
  · apply abs_integral_cube_le hl
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg.value x hx)).trans
      ((hf.deriv x hx _).trans (hb x hx))

/-- For real Laplacian loads, replace the potential difference by the
constant-coefficient solution, then replace the primed potential and the
coefficient ratio. -/
theorem real_variation (d : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) (j : regularPair d γ)
      (m : ℤ) (ν : Ioi (0 : ℝ)) (s a T δ : ℝ), Bounds hg j m ν s a R T δ →
      let l := (3 : ℝ)^m
      let Q := openCube (0 : Vec d) l
      ∀ f g p p' : Vec d → ℝ, Test Q f → Test Q g →
      represents Q ν 0 (anchoredStream hg ⟨j.1, j.2.1⟩) (euclideanCoordLaplacian f) p →
      represents Q ν 0 (anchoredStream hg ⟨flipZero j.1, j.2.2⟩) (euclideanCoordLaplacian f) p' →
      (∀ x ∈ Q, |p' x - -a⁻¹ * f x| ≤ δ * l^2 * a⁻¹) →
      |a^2 * (∫ x in Q, euclideanCoordLaplacian g x * (p x - p' x)) -
        2 * ∫ x in Q, g x * fderiv ℝ f x (drift j.1 x)| ≤ C * T * δ * l^(d+3) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hpot⟩ := potential_holder d hd
  refine ⟨4 * Real.sqrt d * (C * R + 2) + 6, by positivity, ?_⟩
  intro γ hg j m ν s a T δ h l Q f g p p' hf htest hp hp' herr
  have ha := h.pos
  have hs := h.coeff
  have hT := h.nonneg
  have hδ := (abs_nonneg _).trans h.close
  have hl : 0 < l := zero_lt_one.trans_le h.side
  have hQ := viscousCube_domain (0 : Vec d) l
  obtain ⟨u, hup, hu⟩ := scalar_lift hp
  obtain ⟨u', hup', hu'⟩ := scalar_lift hp'
  have hb (x : Vec d) (hx : x ∈ Q) : |p' x| ≤ 2 * a⁻¹ := by
    calc
      _ ≤ |p' x - -a⁻¹ * f x| + |-a⁻¹ * f x| := by
        simpa only [sub_add_cancel] using abs_add_le (p' x - -a⁻¹ * f x) (-a⁻¹ * f x)
      _ ≤ 1 * a⁻¹ + a⁻¹ * 1 := by
        rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha)]
        exact add_le_add ((herr x hx).trans (mul_le_mul_of_nonneg_right h.small (by positivity)))
          (mul_le_mul_of_nonneg_left (hf.value x hx) (by positivity))
      _ = _ := by ring
  have hph := hpot hg ⟨flipZero j.1, j.2.2⟩ m ν s a R hs ha hR h.ratio h.regular
    h.side f p' hf hp'.1 hb u' hup' hu'
  let b := fun x => (2 * p' x) • drift j.1 x
  have hweak := flip_difference_weak hg ⟨j.1, j.2.1⟩ j.2.2 ν hQ _ u u' hu hu' p' hup'.symm
  have hhold := drift_load_holder hT (inv_pos.mpr ha).le (mul_nonneg hC.le hR)
    j.1 p' h.side hb hph h.speed h.lip
  have hcont : Continuous b := (continuous_const.mul hp'.1).smul (continuous_drift j.1)
  have hpair := compare_test hl hs htest h.load b hcont (by positivity) (by positivity)
    hhold (u - u') hweak
  have he : (∫ x in Q, euclideanCoordLaplacian g x * (u - u').toH1Function.toFun x) =
      ∫ x in Q, euclideanCoordLaplacian g x * (p x - p' x) := by
    apply integral_congr_ae
    filter_upwards [hup, hup'] with x hx hx'
    change euclideanCoordLaplacian g x * (u.toH1Function - u'.toH1Function).toFun x = _
    rw [H1Function.sub_toFun]
    change euclideanCoordLaplacian g x * (u.toH1Function.toFun x - u'.toH1Function.toFun x) = _
    rw [hx, hx']
  have he' : s⁻¹ * (∫ x in Q, vecDot (b x) (euclideanGradient g x)) =
      2 * s⁻¹ * (∫ x in Q, p' x * fderiv ℝ g x (drift j.1 x)) := by
    dsimp [b]
    simp_rw [vecDot_smul_left, directional, mul_assoc, integral_const_mul]
    ring
  rw [he, he'] at hpair
  obtain ⟨hJ, hD⟩ := drift_test hl j.1 h.speed hf htest hp'.1 herr
  exact combine m ha hs (mul_nonneg hC.le hR) hT h.ratio h.close h.side hpair hJ hD

end SpontaneousStochasticity.PathResults.GreenVariation
