module

public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Scale.Path
public import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Deductions.Covariance.Laws
import SpontaneousStochasticity.Scale.KilledResolvent

/-! # Affine covariance of the viscous path laws -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess Scale
open scoped NNReal

variable {d : ℕ}

/-- Shifting a path by the negative translation sends the original law to
the law at the translated sample. -/
theorem viscousPathLaw_translate (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (z x : Vec d) :
    (livePathLawFor hd hgamma j nu (x + z)).map (affinePullbackPath z 1 1) =
      livePathLawFor hd hgamma (Gauge.translateOmegaReg z j) nu x :=
  Deductions.Covariance.viscousPathLaw_translate
    Deductions.Covariance.viscousLaws killedResolventRep_triadic
    hd hgamma j nu z x

/-- Dilation by the inverse spatial scale and multiplication of the clock
send the law to the dilated sample with its rescaled viscosity. -/
theorem viscousPathLaw_dilate (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (l : ℤ) (x : Vec d) :
    let s : ℝ := (3 : ℝ) ^ l
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let nu' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-gamma * (l : ℝ)) * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) nu.2⟩
    (livePathLawFor hd hgamma j nu (s • x)).map (affinePullbackPath 0 s t.toNNReal) =
      livePathLawFor hd hgamma (Gauge.dilateOmegaReg l j) nu' x :=
  Deductions.Covariance.viscousPathLaw_dilate
    Deductions.Covariance.viscousLaws killedResolventRep_triadic
    hd hgamma j nu l x

end SpontaneousStochasticity.Viscous
