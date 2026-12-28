module

public import SpontaneousStochasticity.Goodexit.Admissible
public import SpontaneousStochasticity.Goodexit.GoodCubeTorsion
import SpontaneousStochasticity.Scale.AffineCube
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Scale.KilledResolvent

/-!
# Translation of the mean-exit equation

At the zero triadic exponent, the affine pullback leaves viscosity and the
unit source fixed. It translates the sample and the cube, including the
continuous boundary representative.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MeasureTheory Resolvent Scale
open scoped ENNReal

variable {d : ℕ} {gamma nu : ℝ}

private theorem exit_dilateOmegaReg_zero (j : OmegaReg d gamma) :
    Gauge.dilateOmegaReg 0 j = j := Subtype.ext (Shell.dilate_zero gamma j.1)

variable [NeZero d]

/-- The closed-cube torsion representative commutes with spatial translation. -/
theorem exit_torsion_translate (hd : 2 ≤ d) (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (hν : 0 < nu) (z y : Vec d) (n : ℤ)
    (x : Vec d) (hx : x ∈ closure (openCube y ((3 : ℝ) ^ n)))
    (hx' : z + x ∈ closure (openCube (z + y) ((3 : ℝ) ^ n))) :
    cubeExitTorsion hd hg j hν (z + y) n ⟨z + x, hx'⟩ =
      cubeExitTorsion hd hg (Gauge.translateOmegaReg z j) hν y n ⟨x, hx⟩ := by
  let r := (3 : ℝ) ^ n
  let P := openCube (z + y) r
  let Q := openCube y r
  let := (killed_openCube_domain (z + y) r).isFiniteMeasure_restrict_volume
  let := (killed_openCube_domain y r).isFiniteMeasure_restrict_volume
  let f : ScalarL2 P := Lp.const 2 (volume.restrict P) 1
  let g : ScalarL2 Q := Lp.const 2 (volume.restrict Q) 1
  have hf : ⇑f =ᵐ[volume.restrict P] fun _ => 1 := Lp.coeFn_const 2 _ _
  have hg' : ⇑g =ᵐ[volume.restrict Q] fun _ => 1 := Lp.coeFn_const 2 _ _
  have hmap := quasiMeasurePreserving_affine_openCube z (z + y) r (s := 1) zero_lt_one
  simp only [inv_one, one_smul, add_sub_cancel_left, div_one] at hmap
  have hload : (fun x => f (z + x)) =ᵐ[volume.restrict Q] fun x => g x :=
    by
      filter_upwards [hmap.ae hf, hg'] with x hfx hgx
      exact hfx.trans hgx.symm
  have h := killedResolvent_triadic_ae hg j z 0 (z + y) r hν (lam := 0) le_rfl f 1
  dsimp only at h
  generalize hs : (3 : ℝ) ^ (0 : ℤ) = s at h
  have hs' : s = 1 := hs.symm.trans (zpow_zero _)
  clear hs
  subst s
  generalize hc : (1 : ℝ)⁻¹ • (z + y - z) = c at h
  have hc' : c = y := hc.symm.trans (by simp)
  clear hc
  subst c
  generalize hr : r / 1 = r' at h
  have hr' : r' = r := hr.symm.trans (div_one _)
  clear hr
  subst r'
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul,
    one_smul, exit_dilateOmegaReg_zero] at h
  have hsolution := h g (by simpa only [one_mul] using hload)
  let u := cubeExitTorsion hd hg j hν (z + y) n
  let v := cubeExitTorsion hd hg (Gauge.translateOmegaReg z j) hν y n
  have hfr : MemLp f ∞ (volume.restrict P) := (memLp_top_const (1 : ℝ)).ae_eq hf.symm
  have hgr : MemLp g ∞ (volume.restrict Q) := (memLp_top_const (1 : ℝ)).ae_eq hg'.symm
  have hur := (killedResolventRep_spec hd hg j (z + y) (zpow_pos (by norm_num) n)
    hν le_rfl f hfr u).2 rfl
  have hvr := (killedResolventRep_spec hd hg (Gauge.translateOmegaReg z j) y (zpow_pos (by norm_num) n)
    hν le_rfl g hgr v).2 rfl
  have hr : 0 < r := by dsimp only [r]; positivity
  have hd' (a : Vec d) : dist (z + a) (z + y) = dist a y := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
  have hc (a : Vec d) (ha : a ∈ closure Q) : z + a ∈ closure P := by
    change a ∈ closure (openCube y r) at ha
    change z + a ∈ closure (openCube (z + y) r)
    rwa [Classical.closure_openCube_eq_supClosedBall _ hr, Metric.mem_closedBall, hd',
      ← Metric.mem_closedBall, ← Classical.closure_openCube_eq_supClosedBall _ hr]
  let e : C(closure Q, closure P) :=
    ⟨fun a => ⟨z + a.1, hc a.1 a.2⟩, Continuous.subtype_mk
      (continuous_const.add continuous_subtype_val) _⟩
  have hb (a : closure Q) (ha : (a : Vec d) ∉ Q) : u.comp e a = v a := by
    rw [ContinuousMap.comp_apply, hvr.1 a ha, hur.1]
    intro h
    apply ha
    change z + a.1 ∈ openCube (z + y) r at h
    change a.1 ∈ openCube y r
    rwa [Classical.openCube_eq_supBall _ hr, Metric.mem_ball, hd', ← Metric.mem_ball,
      ← Classical.openCube_eq_supBall _ hr] at h
  have hae : ∀ᵐ a ∂volume.restrict Q, ∀ ha : a ∈ closure Q, u.comp e ⟨a, ha⟩ = v ⟨a, ha⟩ := by
    filter_upwards [hmap.ae hur.2, hvr.2, hsolution] with a ha hb' hs hQ
    exact (ha (hc a hQ)).symm.trans (hs.trans (hb' hQ))
  have he := killed_rep_ext (killed_openCube_domain y r).isOpen hb hae
  exact congrArg (fun w : C(closure Q, ℝ) => w ⟨x, hx⟩) he

end SpontaneousStochasticity.Goodexit
