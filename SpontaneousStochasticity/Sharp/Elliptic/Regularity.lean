module

public import SpontaneousStochasticity.Sharp.Interfaces
public import SpontaneousStochasticity.Statements.Defs.EffectiveDiffusivity
import SpontaneousStochasticity.Viscous.Exist.Representative
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.CutoffRegularity.Regularity
import Algsuperdiff.Section5.Support.ComparatorComparison

/-! # A common boundary Hölder estimate on the comparison cube -/

public section

namespace SpontaneousStochasticity.Sharp.Elliptic

open Homogenization MeasureTheory Set Gauss Viscous Holdercut Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support Homogenization.Book.Ch02
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The Hölder estimate for continuous representatives of zero-trace solutions
on a centered cube, for every admissible divergence load. -/
@[expose] def regularityAt {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (j : OmegaReg d γ) (m : ℤ) (ν : Ioi (0 : ℝ)) (s C : ℝ) : Prop :=
  let l := (3 : ℝ) ^ m
  let Q := openCube (0 : Vec d) l
  ∀ (g : Vec d → Vec d), holdercutDataSeminorm Q g < ∞ →
    ∀ (u : H10Function Q),
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + anchoredStream hg j x) Q u.toH1Function g →
      ∀ v : Vec d → ℝ, ContinuousOn v Q → v =ᵐ[volume.restrict Q] u.toH1Function.toFun →
        ∀ x ∈ Q, ∀ y ∈ Q, Real.sqrt l * |v x - v y| ≤
          C * holdercutEstimateDatum m 0 s u.toH1Function.toFun g * Real.sqrt (euclideanDist x y)

/-- The closure regularity theorem yields a bounded-depth measurable event
with failure probability at most a constant times the fourth power of the disorder. -/
theorem regularity_event (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (g₀ : Ioc (0 : ℝ) (1 / 32)) (C : ℝ), 0 < C ∧
      ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ g₀.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (m : ℤ) (ν : Ioi (0 : ℝ)),
          ∃ E : Set (ShellSequence d), MeasurableSet E ∧
            P.toMeasure Eᶜ ≤ ENNReal.ofReal (C * γ ^ 4) ∧
            ∀ j ∈ E, ∃ hj : j ∈ OmegaReg d γ,
              regularityAt hg ⟨j, hj⟩ m ν (effectiveDiffusivity P hP m ν) C := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨kC, C1, R, g₀, _, _, hR, hg₀, hg₀32, hcap, hreg⟩ :=
    CutoffRegularity.cutoff_regularity d cstar hcstar
  let N : ℕ := ⌈17 * R⌉₊
  let C := R * (3 : ℝ) ^ ((N : ℝ) / 4)
  have hR₀ : 0 < R := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hRC : R ≤ C := by
    dsimp [C]
    exact le_mul_of_one_le_right hR₀.le (Real.one_le_rpow (by norm_num) (by positivity))
  refine ⟨⟨g₀, hg₀, hg₀32⟩, C, hC, ?_⟩
  intro γ hg hγ P hP m ν
  have hα : (1 / 2 : ℝ) ≤ 1 - R * Real.sqrt γ := by
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) hR₀.le).trans hcap
    linarith
  obtain ⟨_, _, hXm, _, htail, hae⟩ := hreg hP hγ m 0 ν (1 / 2) (by norm_num) hα
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  let X := CutoffRegularity.literalCutoffDepth hP ν C1 (1 / 2) kC m (0 : Vec d)
  let E := Zᶜ ∩ {j | X j < N}
  refine ⟨E, hZm.compl.inter (measurableSet_lt hXm measurable_const), ?_, ?_⟩
  · have heq : Eᶜ = Z ∪ {j | N ≤ X j} := by
      ext j
      simp only [E, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, not_and_or, not_not, not_lt, mem_union]
    rw [heq]
    refine (measure_union_le _ _).trans ?_
    rw [hZ0, zero_add]
    refine (htail N).trans (ENNReal.ofReal_le_ofReal ?_)
    have hN : 17 * R ≤ (N : ℝ) := Nat.le_ceil _
    have hγ₀ := hg.1
    have hnum : -((1 - (1 / 2 : ℝ)) ^ 2 * ((N : ℝ) - R)) / (R * γ) ≤ -4 / γ := by
      have he : -4 / γ = (-4 * R) / (R * γ) := by field_simp
      rw [he]
      apply (div_le_div_iff_of_pos_right (mul_pos hR₀ hγ₀)).mpr
      linarith
    have hlog : -4 / γ ≤ 4 * Real.log γ := by
      have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hγ₀)
      rw [Real.log_inv] at hh
      rw [div_eq_mul_inv]
      linarith
    have hpow : Real.exp (4 * Real.log γ) = γ ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hγ₀]
    have hh := Real.exp_le_exp.mpr (hnum.trans hlog)
    rw [hpow] at hh
    exact (mul_le_mul_of_nonneg_left hh hR₀.le).trans
      (mul_le_mul_of_nonneg_right hRC (pow_nonneg hγ₀.le _))
  · intro j hj
    have hjgood := fun hbad => hj.1 (hZ hbad)
    have hjgood' := not_not.mp hjgood
    obtain ⟨_, hjreg, hjreg'⟩ := hjgood'
    refine ⟨hjreg, ?_⟩
    let l := (3 : ℝ) ^ m
    let Q := openCube (0 : Vec d) l
    intro g hG u hu v hv hva x hx y hy
    have h := (hjreg' true none (by simp) g hG u.toH1Function
      (by simpa only [Option.elim_none, ite_true, one_smul] using hu) (closure Q)
      (Or.inr ⟨rfl, u, rfl⟩)).1
    obtain ⟨r, hra, hrc, _, hr⟩ := h
    rw [inter_eq_right.mpr subset_closure] at hra
    have hQ := (viscousCube_domain (0 : Vec d) l).isOpen
    have he := Measure.eqOn_open_of_ae_eq (hva.trans hra.symm) hQ hv (hrc.mono subset_closure)
    rw [he hx, he hy]
    have hp : (3 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ)) = Real.sqrt l := by
      dsimp [l]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
    have hr' := hr x (subset_closure hx) y (subset_closure hy)
    rw [hp, ← Real.sqrt_eq_rpow] at hr'
    refine hr'.trans ?_
    have hX : (X j : ℝ) ≤ N := by exact_mod_cast (show X j < N from hj.2).le
    have hdepth : (3 : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (X j : ℝ) / 2) ≤ (3 : ℝ) ^ ((N : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hs : 0 < (effectiveDiffusivity P hP m ν : ℝ) := (effectiveDiffusivity P hP m ν).2
    have hd₀ : 0 ≤ holdercutEstimateDatum m 0 (effectiveDiffusivity P hP m ν) u.toH1Function.toFun g := by
      unfold holdercutEstimateDatum SpontaneousStochasticity.Classical.normalizedCubeOscillation
      exact add_nonneg (normalizedL2On_nonneg _ _) (by positivity)
    change R * (3 : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (X j : ℝ) / 2) * _ * _ ≤ _
    dsimp [C]
    gcongr

end SpontaneousStochasticity.Sharp.Elliptic
