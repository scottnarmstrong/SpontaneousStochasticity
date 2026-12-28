module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.DilatedWindow
public import SpontaneousStochasticity.Statements.Defs.Yaglom.EVec
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WholeL2
public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # Smooth cutoffs at real radii -/

public section

namespace SpontaneousStochasticity.Deductions.Mass

open Filter Homogenization TopologicalSpace Set Yaglom CurrentResults MarkovProcess
open scoped Distributions Topology

variable {d : ℕ}
local notation "E" => EVec d
local notation "Test" => 𝓓((⊤ : Opens (Vec d)), ℝ)

theorem dilated_derivative (chi : Test) (R : PosReal) (x : Vec d) (i : Fin d) :
    fderiv ℝ (⇑(dilatedWindow chi R)) x (basisVec i) =
      R.1⁻¹ * fderiv ℝ (⇑chi) (R.1⁻¹ • x) (basisVec i) := by
  change fderiv ℝ ((⇑chi) <| R.1⁻¹ • ·) x (basisVec i) = _
  rw [fderiv_comp_smul]
  rfl

theorem dilated_support (chi : Test) (R : PosReal) :
    tsupport (⇑(dilatedWindow chi R)) =
      (fun x : Vec d => R.1⁻¹ • x) ⁻¹' tsupport (⇑chi) := by
  let H : Vec d ≃ₜ Vec d := Homeomorph.smulOfNeZero R.1⁻¹ (inv_ne_zero R.2.ne')
  exact tsupport_comp_eq_preimage (⇑chi) H

/-- A fixed compact buffer still contains a neighborhood of the window after dilation. -/
theorem dilated_buffer (chi zeta : Test)
    (hzeta : tsupport (⇑chi) ⊆ interior {x | zeta x = 1}) (R : PosReal) :
    tsupport (⇑(dilatedWindow chi R)) ⊆ interior {x | dilatedWindow zeta R x = 1} := by
  rw [dilated_support]
  have h : Continuous (fun x : Vec d => R.1⁻¹ • x) := by fun_prop
  intro x hx
  exact interior_maximal (show (fun y : Vec d => R.1⁻¹ • y) ⁻¹'
    interior {y | zeta y = 1} ⊆ {y | dilatedWindow zeta R y = 1} from
      fun y hy => show zeta (R.1⁻¹ • y) = 1 from
        interior_subset (s := {x | zeta x = 1}) hy) (isOpen_interior.preimage h) (hzeta hx)

/-- Every fixed compact test has support in a Euclidean ball. -/
theorem cutoff_radius (chi : Test) :
    ∃ rho : ℝ, 1 ≤ rho ∧ ∀ x ∈ tsupport (⇑chi), ‖HilbertVec.ofVec x‖ < rho := by
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  obtain ⟨r, hr⟩ := (chi.hasCompactSupport.comp_homeomorph e.toHomeomorph).isCompact.isBounded.subset_ball (0 : E)
  refine ⟨max 1 r, le_max_left _ _, fun x hx => ?_⟩
  have he : HilbertVec.ofVec x ∈ tsupport (⇑chi ∘ e.toHomeomorph) := by
    rw [tsupport_comp_eq_preimage (⇑chi) e.toHomeomorph]
    exact hx
  exact (by simpa only [Metric.mem_ball, dist_zero_right] using hr he : ‖HilbertVec.ofVec x‖ < r).trans_le
    (le_max_right _ _)

/-- Uniform size, Lipschitz bound and support of each fixed coordinate derivative. -/
theorem cutoff_derivative_bounds (chi : Test) (i : Fin d) :
    ∃ M rho : ℝ, 0 ≤ M ∧ 1 ≤ rho ∧
      (∀ x : E, ‖fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec i)‖ ≤ M) ∧
      (∀ x y : E, ‖fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec i) -
          fderiv ℝ (⇑chi) (WithLp.ofLp y) (basisVec i)‖ ≤ M * ‖x - y‖) ∧
      ∀ x : E, fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec i) ≠ 0 → ‖x‖ < rho := by
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let g : E → ℝ := fun x => fderiv ℝ (⇑chi) (e x) (basisVec i)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (((chi.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).comp e.contDiff)
  have hc : HasCompactSupport g := (chi.hasCompactSupport.fderiv_apply ℝ (basisVec i)).comp_homeomorph e.toHomeomorph
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hc (by simp)
  obtain ⟨rho, hrho, hs⟩ := cutoff_radius chi
  let M := max B (K : ℝ)
  refine ⟨M, rho, K.2.trans (le_max_right _ _), hrho,
    fun x => (hB x).trans (le_max_left _ _), ?_, fun x hx => ?_⟩
  · intro x y
    have hh : ‖g x - g y‖ ≤ (K : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hK.dist_le_mul x y
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact hs (WithLp.ofLp x) ((tsupport_fderiv_apply_subset ℝ _)
      (subset_tsupport _ hx))

/-- The estimate of Lemma 10.9 on an expanding cutoff, with loss of one
eighth of a power of its radius. -/
theorem expanding_cutoff_sobolev {gamma : ℝ} {L : Vec d → PathLaw d}
    (hcut : CutoffBounds gamma L) (u v : WholeL2 d) (hu : HasPathGeneratorValue L ⊤ u v)
    (zeta : Test) (s : ℝ) (hs : s < 1 - gamma / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : PosReal, 1 ≤ R.1 →
      HasSobolevNormLE s (fun x => dilatedWindow zeta R x * u x)
        (C * R.1 ^ (1 / 8 : ℝ) * ‖u - v‖) := by
  obtain ⟨C, hC, hcut⟩ := hcut s hs (1 / 8) (by norm_num)
  obtain ⟨rho, hrho, hsp⟩ := cutoff_radius zeta
  obtain ⟨M, hM, hbound, _, hgrad⟩ := Domain.domain_cutoff_smooth_bounds zeta
  let B := (d : ℝ) * M
  refine ⟨C * rho ^ (1 / 8 : ℝ) * (M + B), by positivity, fun R hR => ?_⟩
  have hRpos := R.2
  have hρR : 1 ≤ rho * R.1 := one_le_mul_of_one_le_of_one_le hrho hR
  have hsup (x : Vec d) : |dilatedWindow zeta R x| ≤ M := hbound _
  have hder (x : Vec d) :
      ‖HilbertVec.ofVec (fun i => fderiv ℝ (⇑(dilatedWindow zeta R)) x (basisVec i))‖ ≤ B := by
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    apply (pi_norm_le_iff_of_nonneg hM).2
    intro i
    rw [dilated_derivative, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)).trans ((hgrad i).1 _)
  have hsp' (x : Vec d) (hx : x ∈ tsupport (⇑(dilatedWindow zeta R))) :
      ‖HilbertVec.ofVec x‖ < rho * R.1 := by
    rw [dilated_support] at hx
    have ht := hsp (R.1⁻¹ • x) hx
    change ‖R.1⁻¹ • HilbertVec.ofVec x‖ < rho at ht
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), ← div_eq_inv_mul] at ht
    exact (div_lt_iff₀ hRpos).mp ht
  have h := hcut ⊤ (Or.inl rfl) u v hu (rho * R.1) hρR (dilatedWindow zeta R) hsp' M B hsup hder
  rw [Real.mul_rpow (by positivity : 0 ≤ rho) hRpos.le] at h
  convert h using 1
  ring

end SpontaneousStochasticity.Deductions.Mass
