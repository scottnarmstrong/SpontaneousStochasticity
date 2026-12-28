module

public import SpontaneousStochasticity.UniformRates.LogMeans.Spatial
import SpontaneousStochasticity.UniformRates.LogMeans.Time
import SpontaneousStochasticity.UniformRates.LogMeans.Viscosity

/-! # Comparing nested spatial means at an arbitrary logarithmic viscosity -/

public section

namespace SpontaneousStochasticity.UniformRates.LogMeans

open Homogenization MeasureTheory Resolvent Set Pairing
open scoped ENNReal

variable {d : ℕ}

/-- Cost of transferring a mean to a nearby time and evaluating there. -/
@[expose] noncomputable def cost (d : ℕ) : ℝ :=
  Real.sqrt (2 ^ d) * Real.sqrt (3 ^ d) + (d : ℝ) ^ (1 / 2 : ℝ)

theorem cost_pos : 0 < cost d := by
  unfold cost
  positivity

private theorem time_error (hd : 2 ≤ d) {r ρ A : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hρ : r / 2 ≤ ρ) (hA : 1 ≤ A) :
    r ^ d * Real.sqrt (3 ^ d) / Real.sqrt (ρ ^ d) ≤
      Real.sqrt (2 ^ d) * Real.sqrt (3 ^ d) * r ^ (3 / 8 : ℝ) * A := by
  have hscale : Real.sqrt (r ^ d) ≤ r ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hr.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr'
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc
    _ ≤ r ^ d * Real.sqrt (3 ^ d) / Real.sqrt ((r / 2) ^ d) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.sqrt_le_sqrt (pow_le_pow_left₀ (half_pos hr).le hρ d))
    _ = Real.sqrt (2 ^ d) * Real.sqrt (3 ^ d) * Real.sqrt (r ^ d) := by
      rw [div_pow, Real.sqrt_div (by positivity)]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    _ ≤ Real.sqrt (2 ^ d) * Real.sqrt (3 ^ d) * r ^ (3 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hA

private theorem space_error {r ρ A : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρ' : ρ ≤ r)
    (hA : 1 ≤ A) :
    A / r ^ (1 / 8 : ℝ) * ((d : ℝ) * ρ) ^ (1 / 2 : ℝ) ≤
      (d : ℝ) ^ (1 / 2 : ℝ) * r ^ (3 / 8 : ℝ) * A := by
  have ha : 0 ≤ A := zero_le_one.trans hA
  rw [Real.mul_rpow (by positivity) hρ.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hρ.le hρ' (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (by positivity)) (by positivity)).trans_eq ?_
  rw [show (1 / 2 : ℝ) = 3 / 8 + 1 / 8 by norm_num,
    Real.rpow_add hr]
  field_simp

private theorem transfer (hd : 2 ≤ d) {r ρ A : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hρ : r / 2 ≤ ρ) (hρ' : ρ ≤ r) (hA : 1 ≤ A)
    (v w : C(closure (openCube (0 : Vec d) 3), ℝ)) (x : closure (openCube (0 : Vec d) 3))
    (F G : ScalarL2 (openCube (0 : Vec d) 3))
    (hv : pairingClosedMapExtension v =ᵐ[volume.restrict (openCube 0 3)] F)
    (hw : pairingClosedMapExtension w =ᵐ[volume.restrict (openCube 0 3)] G)
    (hFG : ‖F - G‖ ≤ r ^ d * Real.sqrt (3 ^ d))
    (hH : halfSize w ≤ ENNReal.ofReal (A / r ^ (1 / 8 : ℝ))) :
    |mean v x ρ - w x| ≤ cost d * r ^ (3 / 8 : ℝ) * A := by
  have hp := (half_pos hr).trans_le hρ
  have hu := hρ'.trans hr'
  have ha := zero_le_one.trans hA
  have h₁ := (mean_change v x w F G hv hw hp hu).trans
    ((div_le_div_of_nonneg_right hFG (Real.sqrt_nonneg _)).trans (time_error hd hr hr' hρ hA))
  have h₂ := (holder_mean w x hp hu (by positivity) hH).trans (space_error hr hp hρ' hA)
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ (mean w x ρ) _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [cost, add_mul, add_mul]

variable [NeZero d] {γ : ℝ}

/-- The two means at the target time can both be compared to one point
value at a nearby time, even when the target Hölder seminorm is infinite. -/
theorem nested (hm : supremaMeasurableStmt) (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (a : Ioi (0 : ℝ)) (j : OmegaReg d γ) (b : Bool)
    (f : UnitLoad (openCube (0 : Vec d) 3)) (x : closure (openCube (0 : Vec d) 3))
    (hA : logAverage hd hg a j.1 ≠ ⊤)
    {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1) :
    let v := unitRep hd hg j.1 b (logViscosity a s) f
    |mean v x r - mean v x (r / 2)| ≤
      2 * cost d * r ^ (3 / 8 : ℝ) * (logAverage hd hg a j.1).toReal := by
  intro v
  obtain ⟨t, ht, hst, hH⟩ := nearby hd hg a j.1 hm hA hs hr hr'
  let w := unitRep hd hg j.1 b (logViscosity a t) f
  let A := (logAverage hd hg a j.1).toReal
  have ha : 1 ≤ A := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hA (one_le_average hd hg a j.1)
  have hw : halfSize w ≤ ENNReal.ofReal (A / r ^ (1 / 8 : ℝ)) := by
    refine le_trans ?_ hH
    unfold holderEnvelope
    refine le_trans ?_ (le_add_left le_rfl)
    refine le_iSup_of_le b ?_
    exact le_iSup (fun g => halfSize (unitRep hd hg j.1 b (logViscosity a t) g)) f
  have hFG := (log_lipschitz hg (if b then killedNegateSample j else j) a hs ht f.1.1).trans
    (mul_le_mul hst (load_norm f) (norm_nonneg _) (by positivity))
  have hboth : ∀ ρ : ℝ, r / 2 ≤ ρ → ρ ≤ r →
      |mean v x ρ - w x| ≤ cost d * r ^ (3 / 8 : ℝ) * A := by
    intro ρ hρ hρ'
    exact transfer hd hr hr' hρ hρ' ha v w x _ _
      (unit_ae hd hg j b (logViscosity a s) f) (unit_ae hd hg j b (logViscosity a t) f) hFG hw
  have h₁ := hboth r (half_le_self hr.le) le_rfl
  have h₂ := hboth (r / 2) le_rfl (half_le_self hr.le)
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ (w x) _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← two_mul, ← mul_assoc, ← mul_assoc]

end SpontaneousStochasticity.UniformRates.LogMeans
