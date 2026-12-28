module

public import SpontaneousStochasticity.Affine.OpenCubeExcess
public import SpontaneousStochasticity.Fixed.AffineSlopes
import SpontaneousStochasticity.Fixed.ExcessIteration

/-! # The fixed-cutoff descent on a progression of concentric cubes -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Filter Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Topology

private theorem fixed_slope_norm {d : ℕ} (g : Vec d) :
    slopeMagnitude g = ‖HilbertVec.ofVec g‖ := by
  apply (sq_eq_sq₀ (slopeMagnitude_nonneg _) (norm_nonneg _)).mp
  rw [slopeMagnitude, Real.sq_sqrt (vecNormSq_nonneg _), HilbertVec.norm_sq_eq_sum_sq]
  simp only [vecNormSq, vecDot, pow_two]

/-- Sublinearity of the corrector makes the affine excess tend to zero and
selects the imposed slope at infinity. -/
theorem fixed_affine_limits_of_sublinearity {d : ℕ} [NeZero d]
    (z : Vec d) (j : ℕ → ℤ) (u : Vec d → ℝ) (e : Vec d)
    (hu : ∀ n, MemLp u 2 (volumeMeasureOn (openCube z ((3 : ℝ) ^ j n))))
    (c : ℕ → ℝ) (g : ℕ → Vec d)
    (hmin : ∀ n, IsAffineMinimizer (openCube z ((3 : ℝ) ^ j n)) u (c n) (g n))
    (hsub : Tendsto (fun n => oscillationScaled (j n) (openCube z ((3 : ℝ) ^ j n))
      (fun x => u x - vecDot e x)) atTop (𝓝 0)) :
    Tendsto (fun n => affineExcessScaled (j n) (openCube z ((3 : ℝ) ^ j n)) u) atTop (𝓝 0) ∧
      Tendsto (fun n => HilbertVec.ofVec (g n)) atTop (𝓝 (HilbertVec.ofVec e)) := by
  let E := fun n => affineExcessScaled (j n) (openCube z ((3 : ℝ) ^ j n)) u
  let O := fun n => oscillationScaled (j n) (openCube z ((3 : ℝ) ^ j n)) (fun x => u x - vecDot e x)
  let C := endpointConst d 1
  have hC : Tendsto (fun n => C * O n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hsub
  have hE (n : ℕ) : 0 ≤ E n :=
    mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
  have he (n : ℕ) : E n + slopeMagnitude (g n - e) ≤ C * O n :=
    (fixed_affine_corrector_endpoints z (j n) (hu n) e (hmin n)).2
  refine ⟨squeeze_zero hE (fun n => (le_add_of_nonneg_right (slopeMagnitude_nonneg _)).trans (he n))
    hC, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := squeeze_zero (fun n => slopeMagnitude_nonneg (g n - e))
    (fun n => (le_add_of_nonneg_left (hE n)).trans (he n)) hC
  exact ht.congr (fun n => fixed_slope_norm (g n - e))

private theorem fixed_progression_decay {α : ℝ} (X b n : ℕ) :
    (3 : ℝ) ^ (-α * ((X + b * n : ℕ) : ℝ)) =
      (3 : ℝ) ^ (-α * (X : ℝ)) * ((3 : ℝ) ^ (-α * (b : ℝ))) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  push_cast
  congr 1
  ring

/-- On the progression starting at the first good scale, the slope is at
most two and the excess has the same decay exponent as the defects.
The side lengths are physical, so the estimate also applies before dividing
by the cutoff scale. -/
theorem exists_fixed_concentric_excess_iteration (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ b : ℕ, 3 ≤ b ∧ ∃ δ D C : ℝ, 0 < δ ∧ 0 < D ∧ 0 < C ∧
      ∀ (z : Vec d) (r : ℤ) (X : ℕ) (a : CoeffField d) (ν s : ℝ), 0 < ν → 0 < s →
      let j : ℕ → ℤ := fun n => r + ((X + b * n : ℕ) : ℤ)
      let Q := fun n => openCube z ((3 : ℝ) ^ j n)
      ∀ (l L : ℕ → ℝ) (hl : ∀ n, 0 < l n) (hL : ∀ n, l n ≤ L n)
        (ha : ∀ n, IsEllipticFieldOn (l n) (L n) (Q n) a),
        (∀ n x, x ∈ Q n → symmPart (a x) = ν • (1 : Mat d)) →
        (∀ n, Affine.openCubeAffineDefect (hl n) (hL n) (ha n) s ≤
          δ * (3 : ℝ) ^ (-α * ((X + b * n : ℕ) : ℝ))) →
        ∀ (v : ∀ n, H1Function (Q n)) (u : Vec d → ℝ) (e : Vec d),
        slopeMagnitude e = 1 → (∀ n, (v n).toFun = u) →
        (∀ n, IsDivFormWeakSolutionOn a (Q n) (v n) 0) →
        ∀ (c : ℕ → ℝ) (g : ℕ → Vec d),
        (∀ n, IsAffineMinimizer (Q n) u (c n) (g n)) →
        Tendsto (fun n => oscillationScaled (j n) (Q n) (fun x => u x - vecDot e x)) atTop (𝓝 0) →
        ∀ n, slopeMagnitude (g n) ≤ 2 ∧
          affineExcessScaled (j n) (Q n) u ≤ D * (3 : ℝ) ^ (-α * ((X + b * n : ℕ) : ℝ)) ∧
          (ν / s) * volumeAverage (openCube z ((3 : ℝ) ^ (j n - 1)))
            (fun x => vecNormSq ((v n).grad x)) ≤ C * (affineExcessScaled (j n) (Q n) u +
              slopeMagnitude (g n)) ^ 2 := by
  obtain ⟨C, hC, hlocal⟩ := Affine.exists_openCube_fixed_cutoff_affine_excess d
  obtain ⟨b, hb, hbsmall⟩ := exists_fixed_excess_step C
  let R := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  let K := C * R
  let K' := 2 * Real.sqrt 3 * R
  have hK : 0 < K := mul_pos hC hR
  have hK' : 0 < K' := by dsimp only [K']; positivity
  obtain ⟨δ, hδ, hδ1, hKδ, habsorb⟩ := exists_fixed_excess_accuracy (d := d) (b := b) hC hK' hα
  refine ⟨b, hb, δ, 4 * (K * δ), C, hδ, by positivity, hC, ?_⟩
  intro z r X a ν s hν hs j Q l L hl hL ha hsym hdef v u e he hv hh c g hmin hsub
  let E := fun n => affineExcessScaled (j n) (Q n) u
  let σ := fun n => slopeMagnitude (g n)
  have hb' : (2 : ℤ) ≤ b := by omega
  have hweak (n : ℕ) := hlocal z (j n) a ν s hν hs (hl n) (hL n) (ha n) (hsym n)
  have hu (n : ℕ) : MemLp u 2 (volumeMeasureOn (Q n)) := hv n ▸ (v n).memL2
  obtain ⟨hElim, hglim⟩ := fixed_affine_limits_of_sublinearity z j u e hu c g hmin hsub
  have hσlim : Tendsto σ atTop (𝓝 1) := by
    have := hglim.norm
    simpa only [← fixed_slope_norm, he, σ] using this
  let η := fun n => Affine.openCubeAffineDefect (hl n) (hL n) (ha n) s
  have hdef' (n : ℕ) : η n ≤ δ := (hdef n).trans
    (mul_le_of_le_one_right hδ.le (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))))
  have hloc (n : ℕ) :=
    hweak n ((hdef' n).trans hδ1) (v n) (hh n) (c n) (g n) ((hv n).symm ▸ hmin n) b hb'
  have hj (n : ℕ) : j (n + 1) - (b : ℤ) = j n := by
    dsimp only [j]
    push_cast
    ring
  let ρ := (3 : ℝ) ^ (-α * (b : ℝ))
  let t := (3 : ℝ) ^ (-α * (X : ℝ))
  have hρ₀ : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have ht₀ : 0 ≤ t := Real.rpow_nonneg (by norm_num) _
  have ht₁ : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))
  have hρ : ρ ≤ (3 : ℝ) ^ (-α) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
        nlinarith only [hα, hb1, mul_nonneg hα.le (sub_nonneg.mpr hb1)])
  have hρ₁ : ρ < 1 := hρ.trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα))
  have hsmall : 4 * K' * (K * δ * t) / (1 - ρ) ≤ 1 / 2 := by
    calc
      _ ≤ (4 * K' * K * δ) / (1 - (3 : ℝ) ^ (-α)) := by
        apply div_le_div₀ (show 0 ≤ 4 * K' * K * δ by positivity)
        · dsimp only [K]
          rw [show 4 * K' * (C * R * δ * t) = 4 * K' * (C * R) * δ * t by ring]
          exact mul_le_of_le_one_right (by positivity) ht₁
        · exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
            (by norm_num) (neg_lt_zero.mpr hα))
        · exact sub_le_sub_left hρ 1
      _ ≤ _ := habsorb
  have hstep (n : ℕ) : E n ≤ E (n + 1) / 2 + (K * δ * t) * ρ ^ n * σ (n + 1) := by
    have h := (hloc (n + 1)).1
    rw [hj n, hv (n + 1)] at h
    change E n ≤ C * (3 : ℝ) ^ (-(b : ℤ)) * E (n + 1) +
      K * η (n + 1) * (E (n + 1) + σ (n + 1)) at h
    have hE₀ : 0 ≤ E (n + 1) :=
      mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
    have hle := mul_le_mul_of_nonneg_right hbsmall hE₀
    have hle' := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hdef' (n + 1)) hK.le).trans hKδ) hE₀
    have hforcing := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdef (n + 1)) hK.le)
      (slopeMagnitude_nonneg (g (n + 1)))
    rw [fixed_progression_decay X b (n + 1), show (3 : ℝ) ^ (-α * (X : ℝ)) = t from rfl,
      show (3 : ℝ) ^ (-α * (b : ℝ)) = ρ from rfl] at hforcing
    have hρpow : ρ ^ (n + 1) ≤ ρ ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ₀ n) hρ₁.le
    have hforce : K * η (n + 1) * σ (n + 1) ≤ (K * δ * t) * ρ ^ n * σ (n + 1) := by
      calc
        _ ≤ K * (δ * (t * ρ ^ (n + 1))) * σ (n + 1) := hforcing
        _ = (K * δ * t) * ρ ^ (n + 1) * σ (n + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρpow
          (mul_nonneg (mul_nonneg hK.le hδ.le) ht₀)) (slopeMagnitude_nonneg (g (n + 1)))
    linarith only [h, hle, hle', hforce, mul_add (K * η (n + 1)) (E (n + 1)) (σ (n + 1))]
  have hslope (n : ℕ) : σ n ≤ σ (n + 1) + K' * (E n + E (n + 1)) := by
    have hm : IsAffineMinimizer (openCube z ((3 : ℝ) ^ (j (n + 1) - (b : ℤ)))) u (c n) (g n) := by
      rw [hj]
      exact hmin n
    have h := fixed_affine_slope_comparison z (j (n + 1)) b (by positivity)
      (hu (n + 1)) (hmin (n + 1)) hm
    rw [hj] at h
    have habs := (abs_slopeMagnitude_sub_slopeMagnitude_le (g (n + 1)) (g n)).trans h
    rw [abs_le] at habs
    have hdiff : -(K' * (E (n + 1) + E n)) ≤ σ (n + 1) - σ n := habs.1
    linarith only [hdiff, mul_add K' (E n) (E (n + 1)), mul_add K' (E (n + 1)) (E n)]
  intro n
  obtain ⟨hσn, hEn⟩ := fixed_excess_iteration_from_infinity
    (show 0 ≤ K * δ * t by positivity) hρ₀ hρ₁ hK'.le hsmall hElim hσlim hstep hslope n
  refine ⟨hσn, ?_, ?_⟩
  · rw [fixed_progression_decay]
    exact hEn.trans_eq (by ring)
  · have hhenergy := (hloc n).2
    simpa only [hv n] using hhenergy

/-- Sum the successive slope changes up to the prescribed slope at
infinity and recover the centered oscillation on the descent progression. -/
theorem fixed_aligned_corrector_decay_of_excess {d : ℕ} [NeZero d] (z : Vec d) (r : ℤ)
    (X b : ℕ) (hb : 0 < b) {α D : ℝ} (hα : 0 < α) (hD : 0 ≤ D)
    (u : Vec d → ℝ) (e : Vec d) (c : ℕ → ℝ) (g : ℕ → Vec d) :
    let j : ℕ → ℤ := fun n => r + ((X + b * n : ℕ) : ℤ)
    let Q := fun n => openCube z ((3 : ℝ) ^ j n)
    (∀ n, MemLp u 2 (volumeMeasureOn (Q n))) →
    (∀ n, IsAffineMinimizer (Q n) u (c n) (g n)) →
    Tendsto (fun n => HilbertVec.ofVec (g n)) atTop (𝓝 (HilbertVec.ofVec e)) →
    (∀ n, affineExcessScaled (j n) (Q n) u ≤ D * (3 : ℝ) ^ (-α * ((X + b * n : ℕ) : ℝ))) →
    let K' := 2 * Real.sqrt 3 * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
    let ρ := (3 : ℝ) ^ (-α * (b : ℝ))
    ∀ n, oscillationScaled (j n) (Q n) (fun x => u x - vecDot e x) ≤
      endpointConst d 1 * (D + 2 * K' * D / (1 - ρ)) *
        (3 : ℝ) ^ (-α * ((X + b * n : ℕ) : ℝ)) := by
  intro j Q hu hmin hlim hE K' ρ n
  let t := (3 : ℝ) ^ (-α * (X : ℝ))
  have hK' : 0 ≤ K' := by dsimp only [K']; positivity
  have ht : 0 ≤ t := Real.rpow_nonneg (by norm_num) _
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hρ' : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hb')
  have hj (k : ℕ) : j (k + 1) - (b : ℤ) = j k := by
    dsimp only [j]
    push_cast
    ring
  have hstep (k : ℕ) : dist (HilbertVec.ofVec (g k)) (HilbertVec.ofVec (g (k + 1))) ≤
      (2 * K' * (D * t)) * ρ ^ k := by
    have hm : IsAffineMinimizer (openCube z ((3 : ℝ) ^ (j (k + 1) - (b : ℤ)))) u (c k) (g k) := by
      rw [hj]
      exact hmin k
    have h := fixed_affine_slope_comparison z (j (k + 1)) b (by positivity)
      (hu (k + 1)) (hmin (k + 1)) hm
    rw [hj] at h
    change slopeMagnitude (g (k + 1) - g k) ≤ K' *
      (affineExcessScaled (j (k + 1)) (Q (k + 1)) u + affineExcessScaled (j k) (Q k) u) at h
    have hlarge := hE (k + 1)
    have hsmall := hE k
    rw [fixed_progression_decay] at hlarge hsmall
    change affineExcessScaled (j (k + 1)) (Q (k + 1)) u ≤ D * (t * ρ ^ (k + 1)) at hlarge
    have hpow : ρ ^ (k + 1) ≤ ρ ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ' _) hρ.le
    have hle := hlarge.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow ht) hD)
    rw [dist_comm, dist_eq_norm]
    change ‖HilbertVec.ofVec (g (k + 1) - g k)‖ ≤ _
    rw [← fixed_slope_norm]
    exact (h.trans (mul_le_mul_of_nonneg_left (add_le_add hle hsmall) hK')).trans_eq (by
      change K' * (D * (t * ρ ^ k) + D * (t * ρ ^ k)) = _
      ring)
  have hd := dist_le_of_le_geometric_of_tendsto ρ (2 * K' * (D * t)) hρ hstep hlim n
  rw [dist_eq_norm] at hd
  change ‖HilbertVec.ofVec (g n - e)‖ ≤ _ at hd
  rw [← fixed_slope_norm] at hd
  refine ((fixed_affine_corrector_endpoints z (j n) (hu n) e (hmin n)).1.trans ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add (hE n) hd)
    (zero_le_one.trans (one_le_endpointConst zero_lt_one))).trans_eq ?_
  rw [fixed_progression_decay]
  change endpointConst d 1 * (D * (t * ρ ^ n) + 2 * K' * (D * t) * ρ ^ n / (1 - ρ)) = _
  ring

end SpontaneousStochasticity.Fixed
