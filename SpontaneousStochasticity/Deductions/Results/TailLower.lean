module

public import SpontaneousStochasticity.Deductions.Results.Thresholds

public import SpontaneousStochasticity.Interfaces.Tailroot
public import SpontaneousStochasticity.Interfaces.Chain
import SpontaneousStochasticity.TailsTheorem.Scale
import SpontaneousStochasticity.Interfaces.Tailroot
import SpontaneousStochasticity.TailsTheorem.Carrier
import SpontaneousStochasticity.Interfaces.Event
import SpontaneousStochasticity.Threshold.Admissibility
import SpontaneousStochasticity.Goodexit.ExitAtScale
import SpontaneousStochasticity.Goodexit.FiniteCube
import SpontaneousStochasticity.Goodexit.OneCube
import SpontaneousStochasticity.Goodexit.ExitProbability
import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import Mathlib.Topology.Algebra.Order.Field
import SpontaneousStochasticity.Event.SelectedProperties
import SpontaneousStochasticity.Event.Threshold
import SpontaneousStochasticity.Chain.Annealed
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # The ballistic lower bound after a triadic dilation -/

public section

open SpontaneousStochasticity.TailsTheorem

namespace SpontaneousStochasticity.Deductions.Results

open Homogenization MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal

private theorem tails_ballistic_time {gamma cstar b₀ v r : ℝ} {t : ℝ≥0}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar)
    (hb : 0 < b₀) (hv : 0 < v) (ht : 0 < t) (hr : 1 ≤ r) :
    let D := Real.sqrt (cstar / gamma)
    let q := (2 - gamma) / (1 - gamma)
    let K := 9 * max b₀ ((max 1 (2 / v)) ^ (3 : ℝ))
    ∃ m : ℤ,
      let T := Real.toNNReal (Real.rpow 3 ((2 - gamma) * (m : ℝ)) * t)
      b₀ ≤ D * T ∧ D * T ≤ K * r ^ q ∧
        (3 : ℝ) ^ m * (r * inviscidSpreadingLength hg hcstar t) < v * D * T := by
  intro D q K
  let a := 2 - gamma
  let base : ℝ := (3 : ℝ) ^ a
  let target := max b₀ ((2 * r / v) ^ q)
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcstar hg.1)
  have ha : 0 < a := by dsimp only [a]; linarith only [hg.2]
  have hq : 0 < q := zero_lt_two.trans_le (tails_exponent_bounds hg).1
  have hq3 : q ≤ 3 := (tails_exponent_bounds hg).2
  have hbase : 1 < base := Real.one_lt_rpow (by norm_num) ha
  have hbase9 : base ≤ 9 := by
    calc
      base ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (sub_le_self _ hg.1.le)
      _ = 9 := by norm_num
  have ht' : 0 < (t : ℝ) := ht
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hstart : 0 < D * (t : ℝ) := mul_pos hD ht'
  have htarget : 0 < target := hb.trans_le (le_max_left _ _)
  obtain ⟨m, hm⟩ := exists_mem_Ioc_zpow (div_pos htarget hstart) hbase
  let k := m + 1
  let s : ℝ := (3 : ℝ) ^ k
  let T := Real.toNNReal (Real.rpow 3 (a * (k : ℝ)) * t)
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hT : (T : ℝ) = base ^ k * t := by
    dsimp only [T]
    have hnonneg : 0 ≤ Real.rpow 3 (a * (k : ℝ)) * (t : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) ht'.le
    rw [Real.coe_toNNReal _ hnonneg]
    change (3 : ℝ) ^ (a * (k : ℝ)) * (t : ℝ) = _
    rw [Real.rpow_mul_intCast (by norm_num : (0 : ℝ) ≤ 3)]
  have hZ : D * (T : ℝ) = base ^ k * (D * (t : ℝ)) := by rw [hT]; ring
  have hlo : target ≤ D * (T : ℝ) := by
    rw [hZ]
    exact (div_le_iff₀ hstart).mp hm.2
  have hup : D * (T : ℝ) ≤ 9 * target := by
    rw [hZ, show k = m + 1 from rfl, zpow_add_one₀ (zero_lt_one.trans hbase).ne']
    calc
      base ^ m * base * (D * (t : ℝ)) = base * (base ^ m * (D * (t : ℝ))) := by ring
      _ ≤ base * target := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hstart).mp hm.1).le
        (zero_lt_one.trans hbase).le
      _ ≤ 9 * target := mul_le_mul_of_nonneg_right hbase9 htarget.le
  have hrpow : 1 ≤ r ^ q := Real.one_le_rpow hr hq.le
  have htarget' : target ≤ max b₀ ((max 1 (2 / v)) ^ (3 : ℝ)) * r ^ q := by
    apply max_le
    · exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hrpow)
    · rw [show 2 * r / v = (2 / v) * r by ring, Real.mul_rpow (by positivity) hr'.le]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr'.le _)
      calc
        (2 / v) ^ q ≤ (max 1 (2 / v)) ^ q :=
          Real.rpow_le_rpow (by positivity) (le_max_right _ _) hq.le
        _ ≤ (max 1 (2 / v)) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hq3
        _ ≤ _ := le_max_right _ _
  refine ⟨k, (le_max_left _ _).trans hlo, hup.trans ?_, ?_⟩
  · rw [show K * r ^ q = 9 * (max b₀ ((max 1 (2 / v)) ^ (3 : ℝ)) * r ^ q) by
      dsimp only [K]; ring]
    exact mul_le_mul_of_nonneg_left htarget' (by norm_num)
  · let Z := D * (T : ℝ)
    have hZpos : 0 < Z := htarget.trans_le hlo
    have hab : 1 / a + q⁻¹ = 1 := by
      dsimp only [a, q]
      have h₁ : 2 - gamma ≠ 0 := ha.ne'
      have h₂ : 1 - gamma ≠ 0 := by linarith only [hg.2]
      field_simp
      ring
    have hR : s * inviscidSpreadingLength hg hcstar t = Z ^ (1 / a) := by
      unfold inviscidSpreadingLength
      rw [show Z = s ^ a * (D * (t : ℝ)) by
        rw [show Z = D * (T : ℝ) from rfl, hZ]
        congr 1
        exact (Real.rpow_zpow_comm (by norm_num : (0 : ℝ) ≤ 3) a k)]
      rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) hstart.le, one_div, Real.rpow_rpow_inv hs.le ha.ne']
      rfl
    have hres : 2 * r / v ≤ Z ^ q⁻¹ := (Real.le_rpow_inv_iff_of_pos (by positivity) hZpos.le hq).mpr
      ((le_max_right b₀ _).trans hlo)
    have hres' : 2 * r ≤ v * Z ^ q⁻¹ := by
      simpa only [mul_comm v] using (div_le_iff₀ hv).mp hres
    have hprod : Z ^ (1 / a) * Z ^ q⁻¹ = Z := by
      rw [← Real.rpow_add hZpos, hab, Real.rpow_one]
    change s * (r * inviscidSpreadingLength hg hcstar t) < v * D * (T : ℝ)
    calc
      s * (r * inviscidSpreadingLength hg hcstar t) =
          r * (s * inviscidSpreadingLength hg hcstar t) := by ring
      _ = r * Z ^ (1 / a) := by rw [hR]
      _ < (2 * r) * Z ^ (1 / a) := mul_lt_mul_of_pos_right (by linarith only [hr'])
        (Real.rpow_pos_of_pos hZpos _)
      _ ≤ (v * Z ^ q⁻¹) * Z ^ (1 / a) :=
        mul_le_mul_of_nonneg_right hres' (Real.rpow_nonneg hZpos.le _)
      _ = _ := by
        rw [mul_assoc, mul_comm (Z ^ q⁻¹), hprod]
        dsimp only [Z]
        ring

/-- The lower bound for the tail in a direction, with strict inequality, after a triadic dilation.
The hypothesis is Proposition 2.11. -/
theorem tailsLower (h_chain : Interfaces.Chain.tailsIvStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (C : ℝ), 0 < C ∧
      ∀ (gamma : ℝ) (hgamma : 0 < gamma ∧ gamma ≤ gamma0.1)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
        let hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hgamma.1, hgamma.2.trans gamma0.2.2⟩
        ∀ (viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d),
          (∀ j nu, IsViscousPathFamily hg j nu (viscous j nu)) →
          ∀ (A : Set (ShellSequence d)) (hAr : A ⊆ OmegaReg d gamma)
            (L : A → Vec d → PathLaw d) (hL : IsInviscidLimitFamily P viscous A hAr L)
            (hMeas : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L)),
            let avg := annealedPathLaw P hL.2.1 hL.2.2.1 L hMeas
            let q := (2 - gamma) / (1 - gamma)
            ∀ (t : ℝ≥0), 0 < t → ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (r : ℝ), 1 ≤ r →
            ENNReal.ofReal (Real.exp (-C * r ^ q)) ≤
              avg.toMeasure {w | r * inviscidSpreadingLength hg hcstar t < vecDot e (w t)} := by
  obtain ⟨gI, hDilation⟩ := tailsIi d hd cstar hcstar
  obtain ⟨gL, B, b₀, v, hB, hb, hv, hBallistic⟩ := h_chain d hd cstar hcstar
  let g : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32} :=
    ⟨min gI.1 gL.1, lt_min gI.2.1 gL.2.1, (min_le_left _ _).trans gI.2.2⟩
  let K := 9 * max b₀ ((max 1 (2 / v)) ^ (3 : ℝ))
  have hK : 0 < K := mul_pos (by norm_num) (hb.trans_le (le_max_left _ _))
  refine ⟨g, B * K, mul_pos hB hK, ?_⟩
  intro gamma hgamma P hP hg viscous hvis A hAr L hL hMeas avg q t ht e he r hr
  have hgI : 0 < gamma ∧ gamma ≤ gI.1 := ⟨hgamma.1, hgamma.2.trans (min_le_left _ _)⟩
  have hgL : 0 < gamma ∧ gamma ≤ gL.1 := ⟨hgamma.1, hgamma.2.trans (min_le_right _ _)⟩
  have hscale := hDilation gamma hgI P hP viscous hvis A hAr L hL hMeas
  have hball := hBallistic gamma hgL P hP viscous hvis A hAr L hL hMeas
  obtain ⟨m, hmin, hmax, hsep⟩ := tails_ballistic_time hg hcstar hb hv ht hr
  let D := Real.sqrt (cstar / gamma)
  let T := Real.toNNReal (Real.rpow 3 ((2 - gamma) * (m : ℝ)) * t)
  let s : ℝ := (3 : ℝ) ^ m
  have hs : 0 < s := zpow_pos (by norm_num) _
  let U : Set (Vec d) := {y | v * D * T ≤ vecDot e y}
  have hU : MeasurableSet U := by
    apply measurableSet_le measurable_const
    unfold vecDot
    fun_prop
  have htL : Measurable (fun w : ContinuousPath (Vec d) => w T) :=
    (ContinuousPath.continuous_eval T).measurable
  have htR : Measurable (fun w : ContinuousPath (Vec d) => s • w t) :=
    (continuous_const (y := s).smul (ContinuousPath.continuous_eval t)).measurable
  have heq := congrArg (fun μ : Measure (Vec d) => μ U) (hscale m t ht)
  change (avg.toMeasure.map (fun w => w T)) U = (avg.toMeasure.map (fun w => s • w t)) U at heq
  rw [Measure.map_apply htL hU, Measure.map_apply htR hU] at heq
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    ((hball e he T hmin).trans (heq.le.trans (measure_mono ?_)))
  · change -(B * K) * r ^ q ≤ -B * D * (T : ℝ)
    calc
      -(B * K) * r ^ q = -B * (K * r ^ q) := by ring
      _ ≤ -B * (D * (T : ℝ)) := mul_le_mul_of_nonpos_left hmax (neg_nonpos.mpr hB.le)
      _ = _ := by ring
  · intro w hw
    change v * D * (T : ℝ) ≤ vecDot e (s • w t) at hw
    rw [vecDot_smul_right] at hw
    exact (mul_lt_mul_iff_right₀ hs).mp (hsep.trans_le hw)

end SpontaneousStochasticity.Deductions.Results
