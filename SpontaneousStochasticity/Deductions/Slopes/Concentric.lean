module

public import SpontaneousStochasticity.Deductions.Slopes.AffineInputs
public import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import SpontaneousStochasticity.Fixed.AffineSlopes
import SpontaneousStochasticity.Deductions.Slopes.Descent
import SpontaneousStochasticity.Fixed.ConcentricIteration
import SpontaneousStochasticity.Fixed.ExcessIteration

/-! # Excess descent at concentric physical cubes -/

public section

namespace SpontaneousStochasticity.Deductions.Slopes

open Homogenization MeasureTheory Filter Fixed Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Topology

private theorem fixed_slope_norm {d : ℕ} (g : Vec d) :
    slopeMagnitude g = ‖HilbertVec.ofVec g‖ := by
  apply (sq_eq_sq₀ (slopeMagnitude_nonneg _) (norm_nonneg _)).mp
  rw [slopeMagnitude, Real.sq_sqrt (vecNormSq_nonneg _), HilbertVec.norm_sq_eq_sum_sq]
  simp only [vecNormSq, vecDot, pow_two]

private theorem fixed_progression_decay {α : ℝ} (X b n : ℕ) :
    (3 : ℝ) ^ (-α * ((X + b * n : ℕ) : ℝ)) =
      (3 : ℝ) ^ (-α * (X : ℝ)) * ((3 : ℝ) ^ (-α * (b : ℝ))) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  push_cast
  congr 1
  ring

/-- On the progression above the good depth, cofinal sublinearity
gives bounded slopes, decaying excess, and the local gradient bound. -/
theorem exists_concentric_descent (hlocal : AffineExcessInput) (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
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
        ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
        Tendsto (fun n => oscillationScaled (j (N n)) (Q (N n)) (fun x => u x - vecDot e x))
          atTop (𝓝 0) →
        Tendsto (fun n => HilbertVec.ofVec (g n)) atTop (𝓝 (HilbertVec.ofVec e)) ∧
        ∀ n, slopeMagnitude (g n) ≤ 2 ∧
          affineExcessScaled (j n) (Q n) u ≤ D * (3 : ℝ) ^ (-α * ((X + b * n : ℕ) : ℝ)) ∧
          (ν / s) * volumeAverage (openCube z ((3 : ℝ) ^ (j n - 1)))
            (fun x => vecNormSq ((v n).grad x)) ≤ C * (affineExcessScaled (j n) (Q n) u +
              slopeMagnitude (g n)) ^ 2 := by
  obtain ⟨C, hC, hlocal⟩ := hlocal d
  obtain ⟨b, hb, hbsmall⟩ := exists_fixed_excess_step C
  let R := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  let K := C * R
  let K' := 2 * Real.sqrt 3 * R
  have hK : 0 < K := mul_pos hC hR
  have hK' : 0 < K' := by dsimp only [K']; positivity
  obtain ⟨δ, hδ, hδ1, hKδ, habsorb⟩ := exists_fixed_excess_accuracy (d := d) (b := b) hC hK' hα
  refine ⟨b, hb, δ, 4 * (K * δ), C, hδ, by positivity, hC, ?_⟩
  intro z r X a ν s hν hs j Q l L hl hL ha hsym hdef v u e he hv hh c g hmin N hN hsub
  let E := fun n => affineExcessScaled (j n) (Q n) u
  let σ := fun n => slopeMagnitude (g n)
  have hb' : (2 : ℤ) ≤ b := by omega
  have hweak (n : ℕ) := hlocal z (j n) a ν s hν hs (hl n) (hL n) (ha n) (hsym n)
  have hu (n : ℕ) : MemLp u 2 (volumeMeasureOn (Q n)) := hv n ▸ (v n).memL2
  obtain ⟨hElim, hglim⟩ := fixed_affine_limits_of_sublinearity z (j ∘ N) u e (fun n => hu (N n))
    (c ∘ N) (g ∘ N) (fun n => hmin (N n)) hsub
  have hσlim : Tendsto (σ ∘ N) atTop (𝓝 1) := by
    change Tendsto (fun n => slopeMagnitude (g (N n))) atTop (𝓝 1)
    simpa only [← fixed_slope_norm, he, Function.comp_apply] using hglim.norm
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
  have hcompare (n : ℕ) : slopeMagnitude (g (n + 1) - g n) ≤ K' * (E (n + 1) + E n) := by
    have hm : IsAffineMinimizer (openCube z ((3 : ℝ) ^ (j (n + 1) - (b : ℤ)))) u (c n) (g n) := by
      rw [hj]
      exact hmin n
    have h := fixed_affine_slope_comparison z (j (n + 1)) b (by positivity)
      (hu (n + 1)) (hmin (n + 1)) hm
    rw [hj n] at h
    exact h
  have hslope (n : ℕ) : σ n ≤ σ (n + 1) + K' * (E n + E (n + 1)) := by
    have habs := (abs_slopeMagnitude_sub_slopeMagnitude_le (g (n + 1)) (g n)).trans (hcompare n)
    rw [abs_le, add_comm (E (n + 1))] at habs
    linarith only [habs.1]
  have hE₀ (n : ℕ) : 0 ≤ E n :=
    mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
  have hi := excess_from_cofinal_scales (show 0 ≤ K * δ * t by positivity)
    hρ₀ hρ₁ hK'.le hsmall hE₀ (fun n => slopeMagnitude_nonneg (g n)) hN hElim hσlim hstep hslope
  have hdist (n : ℕ) : dist (HilbertVec.ofVec (g n)) (HilbertVec.ofVec (g (n + 1))) ≤
      (8 * K' * (K * δ * t)) * ρ ^ n := by
    have hpow : ρ ^ (n + 1) ≤ ρ ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ₀ n) hρ₁.le
    have hEt := (hi (n + 1)).2.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    rw [dist_comm, dist_eq_norm]
    change ‖HilbertVec.ofVec (g (n + 1) - g n)‖ ≤ _
    rw [← fixed_slope_norm]
    exact ((hcompare n).trans (mul_le_mul_of_nonneg_left (add_le_add hEt (hi n).2) hK'.le)).trans_eq (by ring)
  obtain ⟨gLimit, hgLimit⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ _ hρ₁ hdist)
  have hge : gLimit = HilbertVec.ofVec e := tendsto_nhds_unique (hgLimit.comp hN) hglim
  refine ⟨hge ▸ hgLimit, fun n => ⟨(hi n).1, ?_, ?_⟩⟩
  · rw [fixed_progression_decay]
    exact (hi n).2.trans_eq (by ring)
  · have hhenergy := (hloc n).2
    simpa only [hv n] using hhenergy

end SpontaneousStochasticity.Deductions.Slopes
