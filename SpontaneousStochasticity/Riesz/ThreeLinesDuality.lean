module

public import SpontaneousStochasticity.Riesz.ThreeLinesDenormalize
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Duality for the scalar three-lines estimate

Ported from IsotropicDrift@d432fc42e448244dbb5143eb474c716d49c50ddc: lean/IsotropicDrift/Proofs/GraphNodesB/l_rough_interpolate.lean
The norming test and approximation are specialized to complex scalars on an arbitrary measure space.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Set Filter
open scoped ENNReal Topology ComplexConjugate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem riesz_eLpNorm_eq_integral {f : X → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div]

/-- A field in `L²` and `L^q` is in `L^p` for `2 ≤ p ≤ q`. -/
private theorem riesz_memLp_between {f : X → ℂ} {p q : ℝ} (hp : 2 ≤ p)
    (hpq : p ≤ q) (h2 : MemLp f 2 μ) (hq : MemLp f (ENNReal.ofReal q) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith only [hp]
  have hq0 : 0 < q := by linarith only [hp, hpq]
  have h2' : Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) μ := by
    have := h2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    rwa [ENNReal.toReal_ofNat] at this
  have hq' : Integrable (fun x => ‖f x‖ ^ q) μ := by
    have := hq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hq0.le] at this
  refine (integrable_norm_rpow_iff h2.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  refine (h2'.add hq').mono' (h2.aestronglyMeasurable.norm.aemeasurable.pow_const p
    |>.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Pi.add_apply]
  rcases le_total ‖f x‖ 1 with h | h
  · rcases (norm_nonneg (f x)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow two_ne_zero, Real.zero_rpow hq0.ne',
        add_zero]
    · exact (Real.rpow_le_rpow_of_exponent_ge h0 h hp).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le h hpq).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))

/-- Duality: `‖ℛH‖_p ≤ max {1, A_q} ‖H‖_p` for a simple field `H`. -/
theorem riesz_threeLines_eLpNorm_simple {M : ℝ} (hM : 0 < M) (S : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
    {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : 2 < q)
    (hS : ∀ r : ℝ, (r = 2 ∨ r = q) → ∀ G : Lp ℂ 2 μ,
      MemLp (⇑G) (ENNReal.ofReal r) μ →
      MemLp (⇑(S G)) (ENNReal.ofReal r) μ ∧
        lpNorm (⇑(S G)) (ENNReal.ofReal r) μ ≤ M * lpNorm (⇑G) (ENNReal.ofReal r) μ) {H : SimpleFunc X ℂ} (hH : MemLp H 2 μ) :
    eLpNorm (S (hH.toLp _)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal M *
        eLpNorm H (ENNReal.ofReal p) μ := by
  have hM0 : 0 ≤ M := hM.le
  have hp0 : 0 < p := by linarith only [hp]
  have hp1 : 1 < p := by linarith only [hp]
  set p' : ℝ := p / (p - 1) with hp'
  have hpc : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp1
  have hp'0 : 0 < p' := hpc.symm.pos
  set F : Lp ℂ 2 μ := S (hH.toLp _) with hF
  have hHq : MemLp (hH.toLp _ : Lp ℂ 2 μ) (ENNReal.ofReal q) μ :=
    (riesz_simple_memLp hH).ae_eq hH.coeFn_toLp.symm
  have hFq : MemLp F (ENNReal.ofReal q) μ :=
    (hS q (Or.inr rfl) _ hHq).1
  have hFp : MemLp F (ENNReal.ofReal p) μ :=
    riesz_memLp_between hp hpq (Lp.memLp F) hFq
  have hHp : MemLp H (ENNReal.ofReal p) μ := riesz_simple_memLp hH
  rw [riesz_eLpNorm_eq_integral hp0 hFp, riesz_eLpNorm_eq_integral hp0 hHp,
    ← ENNReal.ofReal_mul hM0]
  refine ENNReal.ofReal_le_ofReal ?_
  set I : ℝ := ∫ x, ‖F x‖ ^ p ∂μ with hI
  set a : ℝ := (∫ x, ‖H x‖ ^ p ∂μ) ^ (1 / p) with ha
  have hI0 : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have ha0 : 0 ≤ a :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  rcases hI0.eq_or_lt with h0 | hIpos
  · rw [← h0, Real.zero_rpow (one_div_ne_zero hp0.ne')]
    exact mul_nonneg hM0 ha0
  -- the dual field
  let conjF (x : X) : ℂ := conj (F x)
  let T (x : X) : ℂ := ((‖F x‖ ^ (p - 2) : ℝ) : ℂ) • conjF x
  have hconj (x : X) : ‖conjF x‖ = ‖F x‖ := Complex.norm_conj _
  have hTn (x : X) : ‖T x‖ = ‖F x‖ ^ (p - 1) := by
    change ‖((‖F x‖ ^ (p - 2) : ℝ) : ℂ) • conjF x‖ = _
    rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hconj]
    rcases (norm_nonneg (F x)).eq_or_lt with h | h
    · rw [← h, mul_zero, Real.zero_rpow (by linarith only [hp])]
    · conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add h, Real.rpow_one]
  have hTp (x : X) : ‖T x‖ ^ p' = ‖F x‖ ^ p := by
    rw [hTn, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    rw [hp']
    have : p - 1 ≠ 0 := by linarith only [hp]
    field_simp
  have hTm : AEStronglyMeasurable T μ := by
    have h1 : AEStronglyMeasurable (fun x => ((‖F x‖ ^ (p - 2) : ℝ) : ℂ))
        μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable F).norm.aemeasurable.pow_const _).aestronglyMeasurable
    have h2 : AEStronglyMeasurable conjF μ := by
      have hc : Continuous (fun v : ℂ => conj v) := Complex.continuous_conj
      exact hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)
    exact h1.smul h2
  have hIint : Integrable (fun x => ‖F x‖ ^ p) μ := by
    have := hFp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hTmem : MemLp T (ENNReal.ofReal p') μ := by
    refine (integrable_norm_rpow_iff hTm (ENNReal.ofReal_pos.mpr hp'0).ne'
      ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp'0.le]
    simpa only [hTp] using hIint
  have hpair : (∫ x, F x * T x ∂μ) = (I : ℂ) := by
    rw [hI, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change F x * (((‖F x‖ ^ (p - 2) : ℝ) : ℂ) * conj (F x)) =
      ((‖F x‖ ^ p : ℝ) : ℂ)
    rw [mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rcases (norm_nonneg (F x)).eq_or_lt with h | h
    · rw [← h, zero_pow two_ne_zero, mul_zero, Real.zero_rpow hp0.ne']
    · rw [← Real.rpow_two, ← Real.rpow_add h, sub_add_cancel]
  -- approximate the dual field by simple fields
  have hmain : I ≤ M * a * I ^ (1 / p') := by
    have hε : ∀ ε : ℝ, 0 < ε → I ≤ M * a * (I ^ (1 / p') + ε) + I ^ (1 / p) * ε := by
      intro ε hε
      obtain ⟨g, hg, hgmem⟩ := hTmem.exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofReal_ne_top
        (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε).ne'
      have hg2 : MemLp g 2 μ := by
        have h := (SimpleFunc.memLp_iff_finMeasSupp (ENNReal.ofReal_pos.mpr hp'0).ne'
          ENNReal.ofReal_ne_top).mp hgmem
        exact (SimpleFunc.memLp_iff_finMeasSupp two_ne_zero ENNReal.ofNat_ne_top).mpr h
      have hdiff : MemLp (fun x => T x - g x) (ENNReal.ofReal p') μ := hTmem.sub hgmem
      have hdiffn : (∫ x, ‖T x - g x‖ ^ p' ∂μ) ^ (1 / p') ≤ ε := by
        have h1 := riesz_eLpNorm_eq_integral hp'0 hdiff
        have h2 : eLpNorm (fun x => T x - g x) (ENNReal.ofReal p') μ ≤
            ENNReal.ofReal ε := hg.le
        rw [h1] at h2
        exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp h2
      have hgn : (∫ x, ‖g x‖ ^ p' ∂μ) ^ (1 / p') ≤ I ^ (1 / p') + ε := by
        have h1 : eLpNorm g (ENNReal.ofReal p') μ ≤
            eLpNorm T (ENNReal.ofReal p') μ +
              eLpNorm (fun x => T x - g x) (ENNReal.ofReal p') μ := by
          have h := eLpNorm_sub_le (μ := μ) (f := T) (g := fun x => T x - g x)
            (p := ENNReal.ofReal p') (ENNReal.one_le_ofReal.mpr hpc.symm.lt.le)
          have e : T - (fun x => T x - g x) = g := by
            funext x
            simp
          rwa [e] at h
        have hTI : (∫ x, ‖T x‖ ^ p' ∂μ) = I := by
          simp only [hTp, hI]
        rw [riesz_eLpNorm_eq_integral hp'0 hgmem, riesz_eLpNorm_eq_integral hp'0 hTmem,
          riesz_eLpNorm_eq_integral hp'0 hdiff, hTI,
          ← ENNReal.ofReal_add (Real.rpow_nonneg hI0 _) (Real.rpow_nonneg
            (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)] at h1
        have h2 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg hI0 _)
          (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)
            _))).mp h1
        exact h2.trans (add_le_add le_rfl hdiffn)
      have h1 := riesz_threeLines_simple hM S hp hpq hq hS hH hg2
      have h2 := riesz_norm_integral_mul_le hpc (f := F) (g := fun x => T x - g x)
        hFp hdiff
      have hint1 : Integrable (fun x => F x * g x) μ := by
        let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') :=
          hpc.ennrealOfReal
        exact memLp_one_iff_integrable.mp (hFp.mul hgmem)
      have hint2 : Integrable (fun x => F x * (T x - g x)) μ := by
        let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') :=
          hpc.ennrealOfReal
        exact memLp_one_iff_integrable.mp (hFp.mul hdiff)
      have hsplit : (I : ℂ) = (∫ x, F x * g x ∂μ) +
          ∫ x, F x * (T x - g x) ∂μ := by
        rw [← hpair, ← integral_add hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        ring
      have h3 : I ≤ ‖∫ x, F x * g x ∂μ‖ +
          ‖∫ x, F x * (T x - g x) ∂μ‖ := by
        have h := norm_add_le (∫ x, F x * g x ∂μ)
          (∫ x, F x * (T x - g x) ∂μ)
        rwa [← hsplit, Complex.norm_real, Real.norm_of_nonneg hI0] at h
      refine h3.trans (add_le_add ?_ ?_)
      · exact h1.trans (mul_le_mul_of_nonneg_left hgn (mul_nonneg hM0 ha0))
      · exact h2.trans (mul_le_mul_of_nonneg_left hdiffn (Real.rpow_nonneg hI0 _))
    have hlim : Tendsto (fun ε : ℝ => M * a * (I ^ (1 / p') + ε) + I ^ (1 / p) * ε)
        (𝓝[>] 0) (𝓝 (M * a * I ^ (1 / p'))) := by
      have hc : Continuous fun ε : ℝ => M * a * (I ^ (1 / p') + ε) + I ^ (1 / p) * ε := by
        fun_prop
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hε)
  have hsplit : I = I ^ (1 / p) * I ^ (1 / p') := by
    rw [← Real.rpow_add hIpos]
    have : 1 / p + 1 / p' = 1 := by
      have h := hpc.inv_add_inv_eq_one
      simpa only [one_div] using h
    rw [this, Real.rpow_one]
  have h := hmain
  nth_rewrite 1 [hsplit] at h
  exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hIpos _)

end SpontaneousStochasticity.Riesz
