module

public import SpontaneousStochasticity.Scale.AffineCube
public import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Scale.WeakTransport
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # Triadic scaling of the killed resolvent -/

public section

namespace SpontaneousStochasticity.Scale

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent ZeroTraceSobolev

variable {d : ℕ} [NeZero d] {gamma : ℝ} {nu lam : ℝ}

private theorem killedResolvent_smul
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (c : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (a : ℝ) (f : ScalarL2 (openCube c r)) :
    killedResolvent hgamma j c r hnu hlam (a • f) =
      a • killedResolvent hgamma j c r hnu hlam f := by
  let hQ := killed_openCube_domain c r
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ hnu
    (killed_anchoredStream_skew hgamma j) (killed_anchoredStream_continuous hgamma j).continuousOn
  have he (g : ScalarL2 (openCube c r)) :
      killedResolvent hgamma j c r hnu hlam g = killedResolventLinear hQ hnu hlam hEll g :=
    (killedResolventLinear_weak_iff hQ hnu hlam hEll g _).1
      ((killedResolvent_weak_iff hgamma j c r hnu hlam g _).2 rfl)
  rw [he, he, map_smul]

/-- Scaling on the scalar classes, allowing a scalar multiple in the pulled-back load. -/
theorem killedResolvent_triadic_ae
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (l : ℤ) (c : Vec d) (r : ℝ) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube c r)) (a : ℝ) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let c' := s⁻¹ • (c - z)
    let r' := r / s
    let hnu' : 0 < b * nu := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hnu
    let hlam' : 0 ≤ t * lam := mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le hlam
    ∀ g : ScalarL2 (openCube c' r'),
      ((fun y => f (z + s • y)) =ᵐ[volume.restrict (openCube c' r')] fun y => a * g y) →
      (fun y => toL2 (killedResolvent hgamma j c r hnu hlam f) (z + s • y))
        =ᵐ[volume.restrict (openCube c' r')]
          fun y => (t * a) * toL2 (killedResolvent hgamma j' c' r' hnu' hlam' g) y := by
  intro s b t j' c' r' hnu' hlam' g hfg
  have hs : 0 < s := zpow_pos (by norm_num) _
  let Q' := openCube c' r'
  obtain ⟨u, hclass, hu⟩ := killedResolvent_exists_weak_lift hgamma j c r hnu hlam f
  obtain ⟨v, hv, hw⟩ := killedWeak_triadic_pullback hgamma j z l c r nu lam f u hu
  have hload : (fun y : Vec d => t * f (z + s • y) - (t * lam) * v.toH1Function.toFun y)
      =ᵐ[volume.restrict Q']
        fun y => ((t * a) • g) y - (t * lam) * v.toH1Function.toFun y := by
    filter_upwards [hfg, Lp.coeFn_smul (t * a) g] with y hy hy'
    change ((t * a) • g) y = (t * a) * g y at hy'
    rw [hy, hy', mul_assoc t a]
  have hw' : IsScalarForcedWeakSolution
      (fun y => (b * nu) • (1 : Mat d) + anchoredStream hgamma j' y) Q'
      (fun y => ((t * a) • g) y - (t * lam) * v.toH1Function.toFun y)
      v.toH1Function := by
    refine ⟨hw.1.ae_eq hload, fun w => (hw.2 w).trans (integral_congr_ae ?_)⟩
    filter_upwards [hload] with y hy
    rw [hy]
  have hvclass := killedResolvent_eq_of_weak_lift hgamma j' c' r' hnu' hlam' ((t * a) • g) v hw'
  rw [killedResolvent_smul] at hvclass
  rw [← hclass, toL2_ofH10Function]
  have he : toL2 (ofH10Function v) =
      (t * a) • toL2 (killedResolvent hgamma j' c' r' hnu' hlam' g) := by
    rw [hvclass, map_smul]
  have hae : toL2 (ofH10Function v) =ᵐ[volume.restrict Q'] v.toH1Function.toFun := by
    rw [toL2_ofH10Function]
    exact v.toH1Function.coeFn_toScalarL2
  filter_upwards [(quasiMeasurePreserving_affine_openCube z c r hs).ae
      u.toH1Function.coeFn_toScalarL2, hae,
    Lp.coeFn_smul (t * a) (toL2 (killedResolvent hgamma j' c' r' hnu' hlam' g))]
      with y hleft hright hsmul
  rw [he, hsmul, hv, ← hleft] at hright
  exact hright.symm

/-- Equation (28), at every point of the transformed closed cube. -/
theorem killedResolventRep_triadic
    (hd : 2 ≤ d) (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (l : ℤ) (c : Vec d) {r : ℝ} (hr : 0 < r)
    (hnu : 0 < nu) (hlam : 0 < lam) (f : KilledBoundedLoad (openCube c r)) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let c' := s⁻¹ • (c - z)
    let r' := r / s
    let hs : 0 < s := zpow_pos (by norm_num) _
    let hr' : 0 < r' := div_pos hr hs
    let hnu' : 0 < b * nu := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hnu
    let hlam' : 0 < t * lam := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hlam
    let g := affineCubePullbackLoad z c r hs f
    ∀ y : closure (openCube c' r'),
      killedResolventRep hd hgamma j c hr hnu hlam.le f.1 f.2 (affineClosedCubeMap z c r hs y) =
        t * killedResolventRep hd hgamma j' c' hr' hnu' hlam'.le g.1 g.2 y := by
  intro s b t j' c' r' hs hr' hnu' hlam' g
  have hf := (killedResolventRep_spec hd hgamma j c hr hnu hlam.le f.1 f.2 _).2 rfl
  have hg := (killedResolventRep_spec hd hgamma j' c' hr' hnu' hlam'.le g.1 g.2 _).2 rfl
  have hfg : (fun y => f.1 (z + s • y)) =ᵐ[volume.restrict (openCube c' r')]
      fun y => (1 : ℝ) * g.1 y := by
    simpa only [one_mul] using (affineCubePullbackLoad_ae z c r hs f).symm
  have h := killedResolvent_triadic_ae hgamma j z l c r hnu hlam.le f.1 1 g.1 hfg
  have hae : (fun y => toL2 (killedResolvent hgamma j c r hnu hlam.le f.1) (z + s • y))
      =ᵐ[volume.restrict (openCube c' r')]
        fun y => t * toL2 (killedResolvent hgamma j' c' r' hnu' hlam'.le g.1) y := by
    simpa only [mul_one] using h
  exact affine_closedCube_eq_of_ae z c r hs hf.1 hg.1 hf.2 hg.2 hae

end SpontaneousStochasticity.Scale
