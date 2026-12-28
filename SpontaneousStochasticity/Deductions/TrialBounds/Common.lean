module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.Deductions.TrialBounds.Bounds
import SpontaneousStochasticity.CurrentResults.Support.Coarse
import SpontaneousStochasticity.CurrentResults.Support.Duality

/-! # Trial support and uniform estimates on the common lattice event -/

public section

namespace SpontaneousStochasticity.Deductions.TrialBounds

open CurrentResults Homogenization MeasureTheory Resolvent Yaglom
open scoped ENNReal

variable {d : ℕ} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} {k : OmegaReg d γ} {M : ℕ+}

open UniformRates Smoothrate

private theorem centered [NeZero d] {hd : 2 ≤ d} {p : ℝ} (h : LatticeLimits hd hg p k)
    (M : ℕ+) :
    cubeLimits hd hg k 0 (pow_pos zero_lt_three M.val) ⟨1, one_pos⟩ p := by
  have hc := h M.val 0 ⟨1, one_pos⟩
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zpow_natCast] at hc
  exact hc

private theorem on_cube [NeZero d] (hres : loadsResidualsStmt) (hd : 2 ≤ d)
    {p t D : ℝ} (hp : 0 < p) (h : LatticeLimits hd hg p k) (b : Bool)
    {K : ℕ → ℝ≥0∞} (hK : GoodFactors K) (hD : 0 ≤ D)
    (hc : Coarse hg (if b then Gauge.negateOmegaReg k else k) M t D K) :
    DualBounds hg (if b then Gauge.negateOmegaReg k else k) M t := by
  obtain ⟨_, T, L, hL, _, _, _, hdist⟩ := centered h M
  have hr (ν : Set.Ioi (0 : ℝ)) (hν : ν.1 ≤ 1) :
      ‖smoothrateViscousOperator hg (if b then killedNegateSample k else k)
        0 ((3 : ℝ) ^ M.val) ν ⟨1, one_pos⟩ - T b‖ ≤ L * ν.1 ^ p := by
    have hpos := mul_nonneg hL.le (Real.rpow_nonneg ν.2.le p)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hpos
    intro f hf
    rw [sub_apply, smoothrateViscousOperator_apply]
    apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
    have he := hdist b ν hν
    unfold operatorDistance at he
    refine le_trans ?_ (le_add_self.trans he)
    exact le_iSup_of_le f (le_iSup_of_le hf.le le_rfl)
  obtain ⟨C, hC, htest⟩ := Support.estimates_of_rate hres hd hK hD hc (T b) hp hr
  exact ⟨C, p, hC, hp, htest⟩

/-- Lemma 10.7. At unit discount, the lattice rate transfers the bounded
subsequence estimate of the support function to every positive viscosity. -/
theorem trialDuality (hgrad : localGradientStmt) (hres : loadsResidualsStmt)
    (hlat : latticeStmt) : trialDualityStmt := by
  intro d hd c hc
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, B, _, hB, h⟩ := hgrad d hd
  obtain ⟨g, hg⟩ := h c hc
  obtain ⟨κ, hκ, l, hl⟩ := hlat d c hd hc
  refine ⟨⟨min g.1 l.1, lt_min g.2.1 l.2.1, (min_le_left ..).trans g.2.2⟩, ?_⟩
  intro γ hγ P hP
  obtain ⟨E, hm, he, hreg, hbound⟩ :=
    hg γ ⟨hγ.1, hγ.2.trans (min_le_left ..)⟩ P hP
  obtain ⟨F, hn, hf, _, hlim⟩ := hl γ ⟨hγ.1, hγ.2.trans (min_le_right ..)⟩ P hP
  refine ⟨E ∩ F, hm.inter hn, ?_, fun _ hx => hreg hx.1, ?_⟩
  · apply (prob_compl_eq_zero_iff (hm.inter hn)).mp
    rw [Set.compl_inter]
    exact measure_union_null ((prob_compl_eq_zero_iff hm).mpr he)
      ((prob_compl_eq_zero_iff hn).mpr hf)
  intro k hk b M t ht ht'
  have hcap : γ ≤ 1 / 32 := (hγ.2.trans (min_le_left ..)).trans g.2.2
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min
    (show γ < 1 / 2 by linarith only [hcap]) (show γ < 2 * (1 - t) by linarith only [ht']))
  obtain ⟨K, _, hK, hG⟩ := hbound k hk.1 a 1 ha (ha'.le.trans (min_le_left ..)) one_pos
  let R := (3 : ℝ) ^ ((1 : ℝ) * M.val)
  have hR : 1 ≤ R := Real.one_le_rpow (by norm_num) (by positivity)
  have hp := div_pos hκ.1 (show (0 : ℝ) < 4 * d by positivity)
  have hb := hB a t
  refine on_cube hres hd hp (hlim k hk.2) b hK
    (D := (1 + 2 * B a t) * R) (mul_nonneg (by positivity) (zero_le_one.trans hR)) ?_
  intro i ν hlo hhi q hq
  have hKi : 1 ≤ (K i).toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (hK.1 i).2.ne (hK.1 i).1
  have hta : t < 1 - a / 2 := by linarith only [ha'.trans_le (min_le_right ..)]
  rw [mul_assoc]
  exact Support.coarse_bound hb (one_le_mul_of_one_le_of_one_le hR hKi)
    ht hta (hγ.1.trans ha) (hG i ν hlo hhi b M) q hq

/-- Lemma 10.7. The zero extensions satisfy the uniform bound at every
positive order below the critical exponent, simultaneously for both signs. -/
theorem uniformSobolev (hgrad : localGradientStmt) (hres : loadsResidualsStmt)
    (hlat : latticeStmt) : uniformSobolevStmt := by
  intro d hd c hc
  obtain ⟨g, h⟩ := trialDuality hgrad hres hlat d hd c hc
  refine ⟨g, fun γ hγ P hP => ?_⟩
  obtain ⟨E, hm, he, hr, hdual⟩ := h γ hγ P hP
  refine ⟨E, hm, he, hr, fun k hk b M s hs hs' => ?_⟩
  obtain ⟨t, hst, ht⟩ := exists_between hs'
  exact uniform_of_dual hs hst (by linarith only [hγ.1, ht])
    (hdual k hk b M t (hs.trans hst) ht)

end SpontaneousStochasticity.Deductions.TrialBounds
