module

public import SpontaneousStochasticity.UniformRates.Transport.Bounds
import SpontaneousStochasticity.UniformRates.Transport.Pullback
import SpontaneousStochasticity.Scale.KilledResolvent
import SpontaneousStochasticity.Shell.Actions

/-! # Triadic covariance of the two-viscosity difference -/

public section

namespace SpontaneousStochasticity.UniformRates.Transport

open Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev

variable {d : ℕ} {γ : ℝ}

/-- Negating the sample commutes with the spatial change of variables. -/
theorem signed_transform (j : OmegaReg d γ) (z : Vec d) (n : ℤ) (a : Bool) :
    Gauge.dilateOmegaReg n (Gauge.translateOmegaReg z (if a then killedNegateSample j else j)) =
      let w := Gauge.dilateOmegaReg n (Gauge.translateOmegaReg z j)
      if a then killedNegateSample w else w := by
  cases a
  · rfl
  · apply Subtype.ext
    exact (congrArg (Shell.dilate γ n) (Shell.translate_negate z j.1)).trans
      (Shell.dilate_negate γ n _)

variable [NeZero d] (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
  (z : Vec d)

/-- Lemma 7.1 applied to both terms of the difference, on scalar classes.
The output acquires the time factor, with no spatial norm loss. -/
theorem scale_bounds (n : ℤ) (r : ℝ) (μ ν lam : Ioi (0 : ℝ)) (K : ℝ) :
    let s := (3 : ℝ) ^ n
    let b := (3 : ℝ) ^ (-γ * (n : ℝ))
    let t := (3 : ℝ) ^ ((2 - γ) * (n : ℝ))
    let v (a : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
      ⟨b * a.val, mul_pos (Real.rpow_pos_of_pos zero_lt_three _) a.2⟩
    let l : Ioi (0 : ℝ) := ⟨t * lam.val, mul_pos (Real.rpow_pos_of_pos zero_lt_three _) lam.2⟩
    let w := Gauge.dilateOmegaReg n (Gauge.translateOmegaReg z j)
    let c := s⁻¹ • (z - z)
    Bounds (R hg w c (r / s) (v μ) l - R hg w c (r / s) (v ν) l) K →
      Bounds (R hg j z r μ lam - R hg j z r ν lam) (t * K) := by
  intro s b t v l w c h
  have hs : 0 < s := zpow_pos zero_lt_three _
  have ht : 0 < t := Real.rpow_pos_of_pos zero_lt_three _
  refine Bounds.pullback (affine_embedding z hs) (inv_pos.mpr (pow_pos hs d))
    (affine_map_volume z z r hs) h ht ?_
  intro f g hfg
  let φ (y : Vec d) := z + s • y
  let m := volume.restrict (openCube c (r / s))
  have he (a : Ioi (0 : ℝ)) :
      (R hg j z r a lam f) ∘ φ =ᵐ[m] fun y => t * R hg w c (r / s) (v a) l g y := by
    have hf : (fun y => f (z + s • y)) =ᵐ[m] fun y => (1 : ℝ) * g y := by
      simpa only [one_mul, Function.comp_def] using hfg.symm
    rw [R_apply, R_apply]
    simpa only [mul_one, Function.comp_def] using
      Scale.killedResolvent_triadic_ae hg j z n z r a.2 lam.2.le f 1 g hf
  let A (a : Ioi (0 : ℝ)) := R hg j z r a lam f
  let B (a : Ioi (0 : ℝ)) := R hg w c (r / s) (v a) l g
  have ha := (Scale.quasiMeasurePreserving_affine_openCube z z r hs).ae
    (Lp.coeFn_sub (A μ) (A ν))
  change (A μ - A ν) ∘ φ =ᵐ[m] fun y => t * (B μ - B ν) y
  filter_upwards [ha, Lp.coeFn_sub (B μ) (B ν), he μ, he ν] with y hy hy' hμ hν
  change A μ (φ y) = t * B μ y at hμ
  change A ν (φ y) = t * B ν y at hν
  change (A μ - A ν) (φ y) = (⇑(A μ) - ⇑(A ν)) (φ y) at hy
  rw [Function.comp_apply, hy, Pi.sub_apply, hμ, hν, hy', Pi.sub_apply, mul_sub]

/-- At scale M − 1 the transformed side is three and the center is zero.
Only the proposition about the two norms needs to be rewritten. -/
theorem scale_from_three (M : ℤ) (a : Bool) (μ ν lam : Ioi (0 : ℝ)) (K : ℝ) :
    let n := M - 1
    let b := (3 : ℝ) ^ (-γ * (n : ℝ))
    let t := (3 : ℝ) ^ ((2 - γ) * (n : ℝ))
    let v (u : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
      ⟨b * u.val, mul_pos (Real.rpow_pos_of_pos zero_lt_three _) u.2⟩
    let l : Ioi (0 : ℝ) := ⟨t * lam.val, mul_pos (Real.rpow_pos_of_pos zero_lt_three _) lam.2⟩
    let w := Gauge.dilateOmegaReg n (Gauge.translateOmegaReg z j)
    let w' := if a then killedNegateSample w else w
    let j' := if a then killedNegateSample j else j
    Bounds (R hg w' 0 3 (v μ) l - R hg w' 0 3 (v ν) l) K →
      Bounds (R hg j' z (3 ^ M) μ lam - R hg j' z (3 ^ M) ν lam) (t * K) := by
  intro n b t v l w w' j' h
  apply scale_bounds hg j' z n (3 ^ M) μ ν lam K
  have hc : ((3 : ℝ) ^ n)⁻¹ • (z - z) = 0 := by rw [sub_self, smul_zero]
  have hr : (3 : ℝ) ^ M / 3 ^ n = 3 := by
    rw [← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), show M - n = 1 by omega, zpow_one]
  have hw : Gauge.dilateOmegaReg n (Gauge.translateOmegaReg z j') = w' :=
    signed_transform j z n a
  rw [hw, hc, hr]
  exact h

end SpontaneousStochasticity.UniformRates.Transport
