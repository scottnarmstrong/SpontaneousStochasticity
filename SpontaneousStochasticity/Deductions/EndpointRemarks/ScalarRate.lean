module

public import SpontaneousStochasticity.Deductions.EndpointRemarks.Frequencies
public import SpontaneousStochasticity.Endpoint.ScaleAlgebra
public import SpontaneousStochasticity.Deductions.Commutator.Main
import SpontaneousStochasticity.Deductions.EndpointRemarks.BandSums
public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Data.Int.NatAbs

/-! # The two dyadic commutator regimes above the critical Sobolev order -/

public section

namespace SpontaneousStochasticity.Deductions.EndpointRemarks

open Endpoint Function Filter MeasureTheory TemperedDistribution LineDeriv
open scoped ENNReal Convolution ContDiff SchwartzMap Topology

open FourierTransform

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ

open Deductions.Commutator
open scoped Real

private theorem summable_lag_kernel {a : ℝ} (ha : 0 < a) :
    Summable (fun z : ℤ => endpointKernel a z.natAbs) := by
  let r : ℝ := (2 : ℝ) ^ (-a / 2)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (by dsimp [r]; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hn : Summable (fun k : ℕ => (1 + (k : ℝ)) * r ^ k) := by
    simp only [add_mul, one_mul]
    exact (summable_geometric_of_norm_lt_one hr).add
      (by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  have hK : Summable (endpointKernel a) := by
    refine Summable.of_nonneg_of_le (fun n => by unfold endpointKernel; positivity) (fun n => ?_) hn
    have hpow : r ^ n = (2 : ℝ) ^ (-a * (n : ℝ) / 2) := by
      unfold r
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [endpointKernel, hpow]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_self_iff.mpr (Or.inr (le_add_of_nonneg_right (Nat.cast_nonneg n)))) (by positivity)
  apply Equiv.intEquivNatSumNat.symm.summable_iff.mp
  refine Summable.sum _ ?_ ?_
  · have hn (n : ℕ) : (Int.ofNat n).natAbs = n := rfl
    simpa only [Function.comp_def, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      Sum.elim_inl, hn] using hK
  · simpa only [Function.comp_def, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      Sum.elim_inr, Int.natAbs_negSucc] using (summable_nat_add_iff 1).mpr hK

private theorem scale_weight_le {γ s : ℝ} (hs : 1 - γ / 2 < s) (n l : ℕ) :
    (2 : ℝ) ^ (-γ * (n : ℝ) / 2) * endpointKernel γ (endpointLag n l) *
        (2 : ℝ) ^ ((1 - γ / 2 - s) * (l : ℝ)) ≤
      (2 : ℝ) ^ (-(γ + s - 1) * (n : ℝ)) * endpointKernel (2 * (1 - s)) (endpointLag n l) := by
  let k := (endpointLag n l : ℝ)
  have hk : (n : ℝ) - l ≤ k := by
    rcases le_or_gt n l with h | h
    · exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (Nat.cast_nonneg _)
    · dsimp [k, endpointLag]
      rw [Int.natAbs_natCast_sub_natCast_of_ge h.le, Nat.cast_sub h.le]
  have hd := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hs.le)
  unfold endpointKernel
  have hre (a b c t : ℝ) : (2 : ℝ) ^ a * (t * (2 : ℝ) ^ b) * (2 : ℝ) ^ c =
      t * (2 : ℝ) ^ (a + b + c) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hre, mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2) |>.mpr ?_)
    (Real.sqrt_nonneg _)
  change -γ * (n : ℝ) / 2 + -γ * k / 2 + (1 - γ / 2 - s) * (l : ℝ) ≤
    -(γ + s - 1) * (n : ℝ) + -(2 * (1 - s)) * k / 2
  linarith only [hd]

private theorem envelope_bound {γ : ℝ} (hg : 0 < γ) {u : L²} {n : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ l, coeff γ u l ≤ D) :
    Summable (fun l => endpointKernel γ (endpointLag n l) * coeff γ u l) ∧
    envelope γ (coeff γ u) n ≤ D * ∑' z : ℤ, endpointKernel γ z.natAbs := by
  let j (l : ℕ) : ℤ := n - (l : ℤ)
  have hj : Injective j := by intro l m hlm; dsimp [j] at hlm; omega
  have H := summable_lag_kernel hg
  have hK (z : ℤ) : 0 ≤ endpointKernel γ z.natAbs := by unfold endpointKernel; positivity
  have hm := (H.comp_injective hj).mul_left D
  have ht (l : ℕ) : endpointKernel γ (endpointLag n l) * coeff γ u l ≤
      D * endpointKernel γ (j l).natAbs := by
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left (h l) (hK (j l))
  have hs := Summable.of_nonneg_of_le (fun l => by unfold endpointKernel coeff; positivity) ht hm
  refine ⟨hs, (hs.tsum_le_tsum ht hm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj H hK hj) hD

private theorem comm_envelope {γ s : ℝ} (hs : 1 - γ / 2 < s) (hs' : s < 1)
    {u v : L²} (hv : B s (ι₂ u) = ι₂ v) (n : ℕ) (hg : γ ≤ 1)
    (hpl : ∀ w : L², ‖𝓕 w‖ = ‖w‖) :
    cost γ n * envelope γ (coeff γ u) n ≤
      (2 : ℝ) ^ (-(γ+s-1) * (n : ℝ)) * Real.sqrt (1 + (n : ℝ)) *
        envelope (2*(1-s)) (coeff (2*(1-s)) u) n := by
  have hc (l : ℕ) : coeff (2*(1-s)) u l ≤ ‖v‖ := by
    rw [coeff, show 1 - 2*(1-s)/2 = s by ring]
    exact band_bound (by linarith) hv l hpl
  have H := envelope_bound (n := n) (by linarith : 0 < 2*(1-s)) (norm_nonneg _) hc
  have ht := H.1.mul_left ((2 : ℝ) ^ (-(γ+s-1) * (n : ℝ)) * Real.sqrt (1 + (n : ℝ)))
  have he (l : ℕ) : cost γ n * (endpointKernel γ (endpointLag n l) * coeff γ u l) ≤
      (2 : ℝ) ^ (-(γ+s-1) * (n : ℝ)) * Real.sqrt (1 + (n : ℝ)) *
        (endpointKernel (2*(1-s)) (endpointLag n l) * coeff (2*(1-s)) u l) := by
    have H' := mul_le_mul_of_nonneg_right (scale_weight_le hs n l)
      (mul_nonneg (Real.sqrt_nonneg (1 + (n : ℝ))) (show 0 ≤ coeff (2*(1-s)) u l by unfold coeff; positivity))
    have hx : (2 : ℝ) ^ ((1-γ/2-s) * (l : ℝ)) * coeff (2*(1-s)) u l = coeff γ u l := by
      unfold coeff
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring
    rw [mul_comm (Real.sqrt _), ← mul_assoc, mul_assoc _ ((2 : ℝ) ^ _) (coeff _ _ _), hx] at H'
    unfold cost
    convert H' using 1 <;> ring
  have ht' := Summable.of_nonneg_of_le (fun l => by unfold cost endpointKernel coeff; positivity) he ht
  unfold envelope
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ht'.tsum_le_tsum he ht

/-- Above the critical Sobolev order, each commutator entry has the
geometric rate with the square-root logarithm from the coefficient modulus. -/
theorem scalar_commutator_rate {gamma s : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    (hs : 1 - gamma / 2 < s) (hs' : s < 1)
    (b : E → ℝ) (hb : Continuous b) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hbound : ∀ x, ‖b x‖ ≤ M)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖b x - b y‖ ≤ A * endpointModulus gamma l)
    (u v : L²) (hv : B s (ι₂ u) = ι₂ v) (m : E) (hm : ‖m‖ ≤ 1)
    (hpos : Commutator.Positive (d := d)) (hneg : Commutator.Negative (d := d))
    (hpl : ∀ w : L², ‖𝓕 w‖ = ‖w‖) :
    let θ := 3 * gamma / 4
    ∃ (T : L² →L[ℂ] L²) (J : 𝓢'(E, ℂ)) (z : L²),
      B (-θ) (lineDerivOp m (ι₂ u)) = ι₂ z ∧
      (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
        (∀ᵐ y ∂volume, g y = b y • f y) → B θ (ι₂ g) = ι₂ x → T t = x) ∧
      B (-θ) J = ι₂ (ContinuousLinearMap.adjoint T z) ∧
      let g (n : ℕ) (x : E) := fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m
      let F (n : ℕ) (x : E) := dyadicSmoothDistribution n J x - b x • g n x
      ∃ C ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ n : ℕ,
        MemLp (F n) 2 volume ∧ MemLp (g n) 2 volume ∧
        lpNorm (F n) 2 volume ≤ C * (2 : ℝ) ^ (-(gamma + s - 1) * (n : ℝ)) *
          Real.sqrt (1 + (n : ℝ)) ∧
        lpNorm (g n) 2 volume ≤ D * (2 : ℝ) ^ ((1 - s) * (n : ℝ)) := by
  let a := (dyadicMollifier 0 : E → ℝ)
  have ha := dyadicMollifier_contDiff (d := d) 0
  have hsup : tsupport a ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (dyadicMollifier_eq_zero 0 (by simpa using h.le))
  obtain ⟨v₀, hv₀⟩ := (show MemSobolev s 2 (ι₂ u) from ⟨v, hv⟩).mono hs.le
  have hlog := memLogarithmicEndpoint_of_besselPotential gamma u v₀ hv₀
  obtain ⟨T, hT, hdual⟩ := multiplier hpos hneg hpl hγ hγ' hA hM hbound hmod
  obtain ⟨J, z, hz, hJ, hF⟩ := band_flux ha hsup (dyadicMollifier_nonneg 0)
    (integral_dyadicMollifier 0) hb hγ hγ' hA (fun l x y => hmod l y x) hbound hT hdual hlog hm
  let δ := 2 * (1-s)
  have hd : 0 < δ := by unfold δ; linarith
  have hd' : δ ≤ 1 := by unfold δ; linarith
  have hc (l : ℕ) : coeff δ u l ≤ ‖v‖ := by
    rw [coeff, show 1 - δ/2 = s by unfold δ; ring]
    exact band_bound (by linarith) hv l hpl
  let K := ‖v‖ * ∑' z : ℤ, endpointKernel δ z.natAbs
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ => by unfold endpointKernel; positivity)
  have hD := derivCost_nonneg a m
  have hC : 0 ≤ commCost a A m := by unfold commCost; positivity
  obtain ⟨C, hdecPos, hdec⟩ := kernel_decay ha hsup
  refine ⟨T, J, z, hz, hT.1, hJ, commCost a A m * K, by positivity,
    C * (4 * π) * K, by positivity, fun n => ?_⟩
  have he : (fun w => ∫ y, kernel a n (w-y) • u y) = dyadicSmooth n (u : E → ℂ) := by
    rw [dyadicSmooth, ← kernel_zero_eq, ← convolution_flip]
    rfl
  have ht : test (kernel_smooth ha n) (kernel_compact hsup n) = dyadicMollifierTest n := by
    ext x y
    rw [test_apply, dyadicMollifierTest_apply]
    simp [kernel, dyadicMollifier]
  obtain ⟨hsum, henv⟩ := envelope_bound (n := n) hd (norm_nonneg _) hc
  have hgrad := band_gradient (kernel_smooth ha n) (kernel_compact hsup n) hd' u n hm hdecPos (hdec n) hsum
  have hf := hF n
  unfold a at he
  have hge : grad (kernel (dyadicMollifier 0) n) u m =
      fun x => fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x m := by
    funext x
    rw [grad, he]
  simp only [hge, ht, dyadicSmoothDistribution] at hf hgrad ⊢
  refine ⟨hf.1, hgrad.1, hf.2.trans ?_, hgrad.2.trans ?_⟩
  · rw [mul_assoc (commCost _ _ _)]
    refine (mul_le_mul_of_nonneg_left (comm_envelope hs hs' hv n hγ' hpl) hC).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henv
      (by positivity : 0 ≤ (2 : ℝ) ^ (-(gamma+s-1) * (n : ℝ)) * Real.sqrt (1 + (n : ℝ)))) hC).trans_eq
      (by unfold K; ring)
  · rw [freq, show δ * (n : ℝ) / 2 = (1-s) * n by unfold δ; ring]
    exact (mul_le_mul_of_nonneg_left henv (by positivity)).trans_eq (by unfold K; ring)

end SpontaneousStochasticity.Deductions.EndpointRemarks
