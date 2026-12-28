module

public import SpontaneousStochasticity.Deductions.Intervals.Schedule
public import SpontaneousStochasticity.PathResults.LocalizedResponse.Probability
public import SpontaneousStochasticity.Sharp.Dyadic.Rates
import SpontaneousStochasticity.Gauss.Event

/-! # The common moment order and the finite union of exceptional sets -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization MeasureTheory Set Gauss Sharp.Dyadic PathResults
open PathResults.LocalizedResponse Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {γ B b u p : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

@[expose] def order (d : ℕ) (γ p : ℝ) : ℝ :=
  p + factor d * gaussianLogScale γ + 1

@[expose] def amp (d : ℕ) (B : ℝ) : ℝ := 2 * B * Real.sqrt (factor d + 2)

theorem amp_pos (d : ℕ) (hB : 0 < B) : 0 < amp d B := by
  have := factor_one d
  unfold amp
  positivity

theorem order_ge_one (d : ℕ) (hp : 1 ≤ p) : 1 ≤ order d γ p := by
  unfold order
  have := factor_one d
  have := gaussianLogScale_ge_one γ
  nlinarith

/-- All orders below the trivial-error range are admissible, and the same
order is paid by the exit threshold. -/
theorem admissible_orders (d : ℕ) (hB : 0 < B) (hb : 0 < b) (hu : 0 < u) (g₀ : Ioc (0:ℝ) (1/32)) :
    ∃ g : Ioc (0:ℝ) (1/32), ∀ γ : ℝ, 0 < γ → γ ≤ g.1 →
      γ ≤ g₀.1 ∧ ∀ p : ℝ, 1 ≤ p → p ≤ γ⁻¹ * (gaussianLogScale γ)⁻¹ ^ 8 →
        order d γ p ≤ B⁻¹ * γ⁻¹ * |Real.log γ|⁻¹ ∧
        order d γ p ≤ b * γ⁻¹ * gaussianLogScale γ ^ (-6 : ℤ) * u := by
  have ht : Tendsto (fun γ : ℝ => γ * gaussianLogScale γ ^ 9) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, Real.rpow_natCast] using
      gaussian_rpow_logScale_tendsto_zero (a := 1) (b := (9 : ℕ)) (by norm_num) (by norm_num)
  have hc : 0 < factor d + 1 := by linarith [factor_one d]
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ ≤ g₀.1 ∧
      γ * gaussianLogScale γ ^ 9 ≤ (factor d + 1)⁻¹ ∧
      max (2*B) (2/(b*u)) ≤ gaussianLogScale γ := by
    filter_upwards [(eventually_le_nhds g₀.2.1).filter_mono nhdsWithin_le_nhds,
      ht.eventually (ge_mem_nhds (inv_pos.mpr hc)),
      gaussian_logScale_tendsto_atTop.eventually_ge_atTop (max (2*B) (2/(b*u)))] with _ h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨g,hg,hg',H⟩ := gaussian_exists_gamma_threshold hev
  refine ⟨⟨g,hg,hg'⟩, ?_⟩
  intro γ hγ hsmall
  obtain ⟨hγ₀,hγℓ,hℓ⟩ := H γ hγ hsmall
  refine ⟨hγ₀,?_⟩
  intro p _ hp
  let ℓ := gaussianLogScale γ
  have hl : 0 < ℓ := gaussianLogScale_pos γ
  have hl' : 1 ≤ ℓ := gaussianLogScale_ge_one γ
  have hlog : 0 < |Real.log γ| := abs_pos.mpr (Real.log_neg hγ (by linarith [hγ₀,g₀.2.2])).ne
  have hd := factor_one d
  have hq : order d γ p ≤ 2/(γ*ℓ^8) := by
    have hh : (factor d + 1)*ℓ ≤ 1/(γ*ℓ^8) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hh : (γ*ℓ^9)*(factor d+1) ≤ 1 := by
        apply (le_div_iff₀ hc).mp
        simpa [one_div] using hγℓ
      nlinarith only [hh]
    have hp' : p ≤ 1/(γ*ℓ^8) := by
      change p ≤ γ⁻¹*ℓ⁻¹^8 at hp
      rw [show γ⁻¹*ℓ⁻¹^8 = 1/(γ*ℓ^8) by field_simp] at hp
      exact hp
    change p + factor d*ℓ + 1 ≤ 2/(γ*ℓ^8)
    calc
      _ ≤ p + (factor d+1)*ℓ := by linarith only [hl']
      _ ≤ 1/(γ*ℓ^8) + 1/(γ*ℓ^8) := add_le_add hp' hh
      _ = _ := by ring
  constructor
  · apply hq.trans
    have h₁ : 2*B*|Real.log γ| ≤ ℓ^8 := by
      have h₂ : 2*B ≤ ℓ := (le_max_left _ _).trans hℓ
      have h₃ : |Real.log γ| ≤ ℓ := le_add_of_nonneg_left zero_le_one
      exact (mul_le_mul h₂ h₃ hlog.le hl.le).trans (by
        rw [← sq]
        exact pow_le_pow_right₀ hl' (by decide : 2 ≤ 8))
    rw [show B⁻¹*γ⁻¹*|Real.log γ|⁻¹ = 1/(B*γ*|Real.log γ|) by field_simp]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hγ.le]
  · apply hq.trans
    rw [zpow_neg, show (6 : ℤ) = ((6:ℕ):ℤ) by decide, zpow_natCast]
    have h₂ : 2 ≤ b*u*ℓ^2 := by
      have h₁ : 2/(b*u) ≤ ℓ := (le_max_right _ _).trans hℓ
      have h₁' := (div_le_iff₀ (by positivity : 0 < b*u)).mp h₁
      exact h₁'.trans (by
        have hh : ℓ ≤ ℓ^2 := by nlinarith only [hl',hl]
        nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ b*u by positivity)])
    rw [show b*γ⁻¹*(ℓ^6)⁻¹*u = b*u/(γ*ℓ^6) by field_simp]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ γ*ℓ^6 by positivity)]

/-- Markov's inequality at the given order controls every translated amplitude. -/
theorem amplitude_tail (hγ : 0 < γ) (hB : 0 < B) (hp : 1 ≤ p)
    (hq : order d γ p ≤ B⁻¹ * γ⁻¹ * |Real.log γ|⁻¹)
    {E : ShellSequence d → ℝ} (hE : amplitude P γ B E) :
    Likely P (Real.exp (-(order d γ p))) (fun j => E j ≤ Real.exp 1 * amp d B *
      Sharp.Dyadic.weight γ (p + gaussianLogScale γ)) := by
  let q := order d γ p
  let ℓ := gaussianLogScale γ
  let v := amp d B * Sharp.Dyadic.weight γ (p+ℓ)
  have hl := gaussianLogScale_pos γ
  have hq1 : 1 ≤ q := order_ge_one d hp
  have hv : 0 < v := by
    unfold v Sharp.Dyadic.weight
    have := amp_pos d hB
    positivity
  have hq' : q ≤ (factor d + 2) * (p+ℓ) := by
    unfold q order
    have h := factor_one d
    have h' := gaussianLogScale_ge_one γ
    nlinarith only [h,h',hp,mul_nonneg (show 0 ≤ factor d by linarith) (show 0 ≤ p by linarith)]
  have hs : Real.sqrt q + Real.sqrt |Real.log γ| ≤
      2 * Real.sqrt (factor d+2) * Real.sqrt (p+ℓ) := by
    rw [mul_assoc, ← Real.sqrt_mul (by linarith [factor_one d] : 0 ≤ factor d+2)]
    have h₁ := Real.sqrt_le_sqrt hq'
    have h₂ := Real.sqrt_le_sqrt (show |Real.log γ| ≤ q by
      unfold q order gaussianLogScale
      have h := factor_one d
      nlinarith only [hp,h,abs_nonneg (Real.log γ),mul_nonneg (sub_nonneg.mpr h) (abs_nonneg (Real.log γ))])
    linarith
  have hm : (∫⁻ j, ENNReal.ofReal (E j)^q ∂P.toMeasure)^q⁻¹ ≤ ENNReal.ofReal v := by
    refine (hE.2.2 q hq1 hq).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold v amp Sharp.Dyadic.weight
    calc
      _ ≤ B * (2 * Real.sqrt (factor d+2) * Real.sqrt (p+ℓ)) * Real.sqrt γ * ℓ^3 := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one
      _ = _ := by ring
  have ht := gaussian_measure_error_gt P.toMeasure hE.2.1 (mul_pos (Real.exp_pos 1) hv)
    (zero_lt_one.trans_le hq1) hv.le hm
  have he : v/(Real.exp 1*v) = Real.exp (-1) := by rw [Real.exp_neg]; field_simp
  rw [he, ← Real.exp_mul, neg_one_mul] at ht
  apply likely_of_bad
  simp only [not_le]
  simpa only [v,mul_assoc] using ht

/-- A finite family of likely properties can be intersected without
requiring the properties themselves to be measurable. -/
theorem likely_all {ι : Type} [Fintype ι] {r : ℝ} (_hr : 0 ≤ r)
    {F : ι → ShellSequence d → Prop} (h : ∀ i, Likely P r (F i)) :
    Likely P ((Fintype.card ι : ℝ)*r) (fun j => ∀ i, F i j) := by
  classical
  choose E hm hprob hgood using h
  refine ⟨⋂ i, E i, MeasurableSet.iInter hm, ?_, ?_⟩
  · rw [compl_iInter, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => hprob i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro j hj i
    exact hgood i j (mem_iInter.mp hj i)

/-- The union bound pays for both controls on every time and grid center. -/
theorem grid_probability {J : ℕ} (hγ : 0 < γ ∧ γ ≤ 1/32)
    (hJ : (J:ℝ) ≤ 2*gaussianLogScale γ) (p : ℝ) :
    (Fintype.card (Fin (J+1) × Grid d γ) : ℝ) *
      (Real.exp (-(order d γ p)) + Real.exp (-(order d γ p))) ≤ Real.exp (-p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  let ℓ := gaussianLogScale γ
  have hh := count_tail d hγ.1 (A := ℓ) le_rfl (p := 0)
    (gaussianLogScale_pos γ).le hJ (grid_card d hγ.1 (by linarith [hγ.2]))
    (Nat.cast_nonneg (Fintype.card (Grid d γ)))
  rw [neg_zero, Real.exp_zero] at hh
  unfold order
  rw [show -(p + factor d * gaussianLogScale γ + 1) =
    -(factor d * gaussianLogScale γ) + (-p-1) by ring, Real.exp_add]
  calc
    _ = ((J+1:ℝ)*(2*(Fintype.card (Grid d γ):ℝ))*Real.exp (-(factor d*ℓ))) *
          Real.exp (-p-1) := by ring
    _ ≤ 1 * Real.exp (-p-1) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)

end

end SpontaneousStochasticity.Deductions.Intervals
