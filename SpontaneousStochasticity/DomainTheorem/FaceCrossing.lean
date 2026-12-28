module

public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import SpontaneousStochasticity.Fractional.FrozenCarrier
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The fractional Sobolev cost of a jump at a cube face -/

public section

namespace SpontaneousStochasticity.DomainTheorem

open Homogenization MeasureTheory Set
open scoped ENNReal

/-- At distance `b` from the upper face, the exterior box used in the jump estimate
has Lebesgue volume exactly `b^d`. -/
theorem domain_face_exterior_volume {d : ℕ} (i : Fin d) (x : Vec d) (b : ℝ) :
    volume (Set.pi univ (fun j => Ioo (x j + if j = i then b else 0)
      ((x j + if j = i then b else 0) + b))) = ENNReal.ofReal b ^ d := by
  classical
  rw [Real.volume_pi_Ioo]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem domain_face_inner_bound {d : ℕ} (i : Fin d) {r s : ℝ} (hs : 0 < s)
    (a : ℝ) {x : Vec d} (hx : x ∈ openCube 0 r) (hb : 0 < r / 2 - x i) :
    ENNReal.ofReal (‖a‖ ^ 2 / (2 * Real.sqrt d) ^ ((d : ℝ) + 2 * s)) *
      ENNReal.ofReal ((r / 2 - x i) ^ (-2 * s)) ≤
      ∫⁻ y : Vec d, ENNReal.ofReal
        (‖(openCube 0 r).indicator (fun _ => a) x -
          (openCube 0 r).indicator (fun _ => a) y‖ ^ (2 : ℕ) /
          ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ^ ((d : ℝ) + 2 * s)) := by
  classical
  let b := r / 2 - x i
  let B := Set.pi univ (fun j => Ioo (x j + if j = i then b else 0)
    ((x j + if j = i then b else 0) + b))
  let p : ℝ := d + 2 * s
  let K : ℝ := 2 * Real.sqrt d
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hK : 0 < K := mul_pos (by norm_num) (Real.sqrt_pos.2 hd)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  calc
    _ = ENNReal.ofReal (‖a‖ ^ 2 / (K * b) ^ p) * volume B := by
      change ENNReal.ofReal (‖a‖ ^ 2 / K ^ p) * ENNReal.ofReal (b ^ (-2 * s)) = _
      rw [show volume B = ENNReal.ofReal b ^ d from domain_face_exterior_volume i x b,
        ← ENNReal.ofReal_pow hb.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow hK.le hb.le, ← Real.rpow_natCast b d,
        show -2 * s = (d : ℝ) - p by simp [p],
        Real.rpow_sub hb]
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ac_rfl
    _ = ∫⁻ _ in B, ENNReal.ofReal (‖a‖ ^ 2 / (K * b) ^ p) := (setLIntegral_const _ _).symm
    _ ≤ _ := by
      refine (setLIntegral_mono' (s := B) ((measurableSet_pi countable_univ).2 (Or.inl
        (fun _ _ => measurableSet_Ioo))) (fun y hy => ?_)).trans
        (setLIntegral_le_lintegral _ _)
      have hcoord (j : Fin d) := hy j (mem_univ j)
      have hout : y ∉ openCube (0 : Vec d) r := by
        intro h
        have h₁ := (h i (mem_univ i)).2
        have h₂ := (hcoord i).1
        simp only [Pi.zero_apply, ite_true, eq_self, b] at h₁ h₂
        linarith
      have hdiff (j : Fin d) : |x j - y j| ≤ 2 * b := by
        have h := hcoord j
        change y j ∈ Ioo (x j + if j = i then b else 0)
          ((x j + if j = i then b else 0) + b) at h
        split_ifs at h <;> exact abs_le.2 ⟨by linarith only [h.2, show 0 < b from hb], by linarith only [h.1, show 0 < b from hb]⟩
      have hnorm : ‖(WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ ≤ K * b := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ j : Fin d, ‖(WithLp.toLp 2 (x - y) :
            EuclideanSpace ℝ (Fin d)) j‖ ^ 2 ≤ d * (2 * b) ^ 2 := by
          calc
            _ ≤ ∑ _j : Fin d, (2 * b) ^ 2 := Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (abs_nonneg _) (hdiff j) 2
            _ = _ := by simp
        refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
        rw [Real.sqrt_mul hd.le, Real.sqrt_sq (by positivity)]
        dsimp [K]
        ring
      have hne : (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
        intro he
        have he' : x i - y i = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) he
        have hi := (hcoord i).1
        simp only [ite_true, eq_self] at hi
        linarith only [he', hi, show 0 < b from hb]
      rw [indicator_of_mem hx, indicator_of_notMem hout, sub_zero]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _)
        (Real.rpow_le_rpow (norm_nonneg _) hnorm hp))

private theorem domain_face_lintegral_top {s r : ℝ} (hs : 1 / 2 < s) (hr : 0 < r) :
    (∫⁻ b in Ioo (0 : ℝ) r, ENNReal.ofReal (b ^ (-2 * s))) = ⊤ := by
  by_contra ht
  have hm : Measurable (fun b : ℝ => ENNReal.ofReal (b ^ (-2 * s))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hf := integrable_toReal_of_lintegral_ne_top hm.aemeasurable ht
  have he : (fun b : ℝ => (ENNReal.ofReal (b ^ (-2 * s))).toReal) =ᵐ[volume.restrict (Ioo 0 r)]
      fun b => b ^ (-2 * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b (hb : b ∈ Ioo 0 r)
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg hb.1.le _)
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp (hf.congr he)
  linarith only [hi, hs]

/-- Integrating over a face patch leaves the divergent one-dimensional distance integral. -/
theorem domain_fractionalEnergy_cube_jump (n : ℕ) {r s a : ℝ}
    (hr : 0 < r) (hs : 1 / 2 < s) (ha : a ≠ 0) :
    Fractional.fractionalEnergy s volume
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (openCube 0 r).indicator
        (fun _ => a) (WithLp.ofLp x)) = ⊤ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let V := Vec (n + 1)
  let W := Vec n
  let e : V ≃ᵐ E := MeasurableEquiv.toLp 2 V
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
  let f : V → ℝ := (openCube 0 r).indicator (fun _ => a)
  let q : V → V → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (‖f x - f y‖ ^ (2 : ℕ) / ‖e (x - y)‖ ^ (((n + 1 : ℕ) : ℝ) + 2 * s))
  rw [Fractional.fractionalEnergy_euclidean_eq,
    he.lintegral_map_equiv _ e]
  have hchange (x : V) :
      (∫⁻ y : E, ENNReal.ofReal
        (‖f (WithLp.ofLp (e x)) - f (WithLp.ofLp y)‖ ^ (2 : ℕ) /
          ‖e x - y‖ ^ (((n + 1 : ℕ) : ℝ) + 2 * s))) = ∫⁻ y : V, q x y := by
    rw [he.lintegral_map_equiv _ e]
    rfl
  have hh : (∫⁻ x : V, ∫⁻ y : V, q x y) = ⊤ := by
    let p : ℝ := ((n + 1 : ℕ) : ℝ) + 2 * s
    let c : ℝ≥0∞ := ENNReal.ofReal (‖a‖ ^ 2 / (2 * Real.sqrt (n + 1 : ℕ)) ^ p)
    have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr
      (div_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) (Real.rpow_pos_of_pos (by positivity) _))).ne'
    let ec : (ℝ × W) ≃ᵐ V :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hec : MeasurePreserving ec ((volume : Measure ℝ).prod (volume : Measure W)) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    let I := Ioo (0 : ℝ) (r / 2)
    let T : Set W := univ.pi (fun _ => Ioo (-r / 4) (r / 4))
    have hT : volume T ≠ 0 := by
      rw [Real.volume_pi_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    let J := Ioo (0 : ℝ) (r / 2)
    let g : ℝ × W → ℝ≥0∞ := fun z => c * ENNReal.ofReal ((r / 2 - z.1) ^ (-2 * s))
    have hg : Measurable g := measurable_const.mul
      ((measurable_const.sub measurable_fst).pow_const _).ennreal_ofReal
    have hvol :
        (∫⁻ z in J ×ˢ T, g z ∂(volume : Measure ℝ).prod (volume : Measure W)) = ⊤ := by
      rw [setLIntegral_prod _ hg.aemeasurable]
      simp_rw [g, setLIntegral_const, mul_comm (_ * _) (volume T), ← mul_assoc]
      have hpow : Measurable (fun x : ℝ => ENNReal.ofReal ((r / 2 - x) ^ (-2 * s))) :=
        ((measurable_const.sub measurable_id).pow_const _).ennreal_ofReal
      rw [lintegral_const_mul _ hpow]
      have hi := (volume.measurePreserving_sub_left (r / 2)).setLIntegral_comp_preimage
        (s := I) measurableSet_Ioo (f := fun b => ENNReal.ofReal (b ^ (-2 * s)))
        (measurable_id.pow_const _).ennreal_ofReal
      have hpre : (fun b : ℝ => r / 2 - b) ⁻¹' I = J := by
        ext b
        change (0 < r / 2 - b ∧ r / 2 - b < r / 2) ↔ (0 < b ∧ b < r / 2)
        constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
      rw [hpre, domain_face_lintegral_top hs (by linarith)] at hi
      rw [hi, ENNReal.mul_top (mul_ne_zero hT hc)]
    apply top_unique
    rw [← hvol, hec.lintegral_map_equiv _ ec]
    refine (setLIntegral_mono' (measurableSet_Ioo.prod
      (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioo)) ?_).trans
      (setLIntegral_le_lintegral _ _)
    rintro ⟨b, t⟩ ⟨hb, ht⟩
    let x := ec (b, t)
    have hx0 : x 0 = b := Fin.insertNth_apply_same (α := fun _ => ℝ) 0 b t
    have hxt (j : Fin n) : x j.succ = t j :=
      Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 b t j
    have hx : x ∈ openCube 0 r := by
      intro i _
      change x i ∈ Ioo (0 - r / 2) (0 + r / 2)
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hx0]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · rw [hxt]
        have hj := ht j (mem_univ j)
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    rw [show g (b, t) = c * ENNReal.ofReal ((r / 2 - x 0) ^ (-2 * s)) by rw [hx0]]
    exact domain_face_inner_bound 0 (by linarith) a hx (by rw [hx0]; linarith [hb.2])
  refine Eq.trans (lintegral_congr ?_) hh
  intro x
  exact hchange x

/-- A nonzero constant on a triadic cube cannot have a finite Sobolev bound
of order strictly between one half and one after zero extension. -/
theorem domain_cube_eq_zero_of_ae_const {d : ℕ} (hd : 0 < d) (M : ℕ+) {s C : ℝ}
    (hs : 1 / 2 < s) (hs' : s < 1)
    (u : Lp ℝ 2 (volume.restrict (triadicCube d M : Set (Vec d))))
    {a : ℝ} (hu : ∀ᵐ x ∂volume.restrict (triadicCube d M : Set (Vec d)), u x = a)
    (h : HasSobolevNormLE s ((triadicCube d M : Set (Vec d)).indicator (⇑u)) C) : u = 0 := by
  let Q : Set (Vec d) := triadicCube d M
  have ha : a = 0 := by
    by_contra hn
    have haj : Fractional.fractionalEnergy s volume
        (fun x : EuclideanSpace ℝ (Fin d) => Q.indicator (fun _ => a) (WithLp.ofLp x)) = ⊤ := by
      cases d with
      | zero => omega
      | succ n => exact domain_fractionalEnergy_cube_jump n (by positivity) hs hn
    obtain ⟨w, v, hw, hv, hC⟩ := h
    have he : Q.indicator (⇑u) =ᵐ[volume] Q.indicator (fun _ => a) :=
      (ae_eq_restrict_iff_indicator_ae_eq (triadicCube d M).isOpen.measurableSet).1 hu
    have he' := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp he
    apply Fractional.not_hasSobolevNormLE_of_fractionalEnergy_eq_top (by linarith) hs' haj C
    refine ⟨w, v, ?_, hv, hC⟩
    filter_upwards [hw, he'] with x hx hxe
    exact hx.trans (congrArg Complex.ofReal hxe)
  apply Lp.ext
  filter_upwards [hu, Lp.coeFn_zero ℝ 2 (volume.restrict Q)] with x hx hx0
  exact (hx.trans ha).trans hx0.symm

end SpontaneousStochasticity.DomainTheorem
