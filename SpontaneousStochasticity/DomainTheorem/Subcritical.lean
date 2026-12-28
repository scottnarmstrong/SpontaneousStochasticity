module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.CurrentOperatorLimit.FourierGradient
import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The subcritical graph-norm estimates -/

public section

namespace SpontaneousStochasticity.DomainTheorem

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace
open Interfaces.Domain
open Algsuperdiff.Section4.Provider.ExcessDecay (zeroExtend)
open scoped Distributions ENNReal SchwartzMap LineDeriv

local notation "E" d => EuclideanSpace ℝ (Fin d)
local notation "L²" d => Lp ℂ 2 (volume : Measure (E d))

private theorem domain_bessel_comm_lineDeriv {d : ℕ} (s : ℝ) (m : E d) (w : 𝓢'(E d, ℂ)) :
    ∂_{m} (besselPotential (E d) ℂ s w) = besselPotential (E d) ℂ s (∂_{m} w) := by
  simp only [lineDeriv_eq_fourierMultiplierCLM, besselPotential,
    ContinuousLinearMap.map_smul_of_tower]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (by fun_prop)]
  rw [mul_comm (fun x : E d => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (s / 2)))
    (fun x : E d => Complex.ofReal (inner ℝ x m))]

private theorem domain_bessel_nonpos_norm_le {d : ℕ} {s : ℝ} (hs : s ≤ 0) (w : L² d) :
    ∃ v : L² d, besselPotential (E d) ℂ s (Lp.toTemperedDistribution w) =
      Lp.toTemperedDistribution v ∧ ‖v‖ ≤ ‖w‖ := by
  apply (Fractional.exists_besselPotential_eq_lp_norm_le_iff s w (norm_nonneg w)).2
  calc
    _ ≤ ∫⁻ x, ‖(FourierTransform.fourier w) x‖ₑ ^ (2 : ℕ) := by
      apply lintegral_mono
      intro x
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2
        (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) hs))
    _ = _ := by
      rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
        ← Lp.enorm_def, ← ofReal_norm, Lp.norm_fourier_eq]

private theorem domain_bound_of_gradient {d : ℕ} {s : ℝ} (hs : s ≤ 1) {f : Vec d → ℝ}
    {B C : ℝ} (h : hasDomainGradientSobolevNormLE (s - 1) f C)
    (w : L² d) (hw : ∀ᵐ x ∂(volume : Measure (E d)), w x = Complex.ofReal (f (WithLp.ofLp x)))
    (hwB : ‖w‖ ≤ B) : HasSobolevNormLE s f (B + C) := by
  obtain ⟨w', D, hw', hD, hC⟩ := h
  have he : w' = w := Lp.ext (EventuallyEq.trans hw' (EventuallyEq.symm hw))
  subst w'
  obtain ⟨v, hv, hvw⟩ := domain_bessel_nonpos_norm_le (sub_nonpos.mpr hs) w
  have hDv (i : Fin d) : ∂_{EuclideanSpace.basisFun (Fin d) ℝ i}
      (Lp.toTemperedDistribution v) = Lp.toTemperedDistribution (D i) := by
    rw [← hv, domain_bessel_comm_lineDeriv, EuclideanSpace.basisFun_apply]
    exact hD i
  have hD₀ (i : Fin d) :
      besselPotential (E d) ℂ ((1 : ℝ) - 1) (Lp.toTemperedDistribution (D i)) =
        Lp.toTemperedDistribution (D i) := by rw [sub_self, besselPotential_zero]; rfl
  obtain ⟨u, hu, hnorm⟩ := CurrentOperatorLimit.exists_besselPotential_norm_le_of_gradient
    (EuclideanSpace.basisFun (Fin d) ℝ) le_rfl v D hDv D hD₀ (fun i => ‖D i‖) (fun _ => le_rfl)
  rw [← hv, besselPotential_besselPotential_apply, sub_add_cancel] at hu
  exact ⟨w, u, hw, hu, hnorm.trans (add_le_add (hvw.trans hwB) hC)⟩

private theorem domain_cutoff_bound {d : ℕ} (zeta : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖zeta x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (zeta.hasCompactSupport.isCompact.image zeta.continuous).isBounded.exists_norm_le
  refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (⇑zeta)
  · exact (hB _ ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · rw [show zeta x = 0 from image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_left _ _

private theorem domain_cutoff_l2 {d : ℕ} {G : Opens (Vec d)}
    {zeta : 𝓓((⊤ : Opens (Vec d)), ℝ)} (hz : tsupport (⇑zeta) ⊆ (G : Set (Vec d)))
    (u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x, ‖zeta x‖ ≤ B) :
    ∃ w : L² d, (∀ᵐ x ∂(volume : Measure (E d)),
      w x = Complex.ofReal (zeta (WithLp.ofLp x) * u (WithLp.ofLp x))) ∧ ‖w‖ ≤ B * ‖u‖ := by
  let Q : Set (Vec d) := G
  let g := CurrentOperatorLimit.oplimitZeroExtendL2 G.isOpen.measurableSet u
  let f : (E d) → ℂ := fun x => Complex.ofReal (zeta (WithLp.ofLp x)) * g x
  have hf : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.comp (zeta.continuous.comp (PiLp.continuous_ofLp _ _))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)
  have he : ∀ᵐ x ∂(volume : Measure (E d)), f x =
      Complex.ofReal (zeta (WithLp.ofLp x) * u (WithLp.ofLp x)) := by
    filter_upwards [CurrentOperatorLimit.oplimitZeroExtendL2_ae G.isOpen.measurableSet u] with x hx
    dsimp only [f]
    rw [hx, ← Complex.ofReal_mul]
    congr 1
    by_cases h : WithLp.ofLp x ∈ Q
    · rw [zeroExtend, Set.indicator_of_mem h]
    · have hzero : zeta (WithLp.ofLp x) = 0 := image_eq_zero_of_notMem_tsupport (fun h' => h (hz h'))
      rw [hzero, zero_mul, zero_mul]
  have hnorm : eLpNorm f 2 volume ≤ eLpNorm (fun x => (B : ℂ) * g x) 2 volume := by
    apply eLpNorm_mono hf
    intro x
    rw [show f x = Complex.ofReal (zeta (WithLp.ofLp x)) * g x from rfl, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)
  have hg : MemLp (fun x => (B : ℂ) * g x) 2 volume := MemLp.const_mul (Lp.memLp g) _
  have hm : MemLp f 2 volume := by
    exact lt_of_le_of_lt hnorm (MemLp.eLpNorm_lt_top hg)
  refine ⟨hm.toLp f, hm.coeFn_toLp.trans he, ?_⟩
  have hnorm' : eLpNorm f 2 volume ≤ ENNReal.ofReal B * eLpNorm (⇑g) 2 volume := by
    refine hnorm.trans ?_
    change eLpNorm ((B : ℂ) • (⇑g)) 2 volume ≤ _
    simpa only [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hB] using
      (eLpNorm_const_smul_le (c := (B : ℂ)) (f := (⇑g)) (p := 2) (μ := volume))
  rw [Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp, ← CurrentOperatorLimit.norm_oplimitZeroExtendL2
    G.isOpen.measurableSet u, Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hnorm').trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB])

/-- The shift-one graph relation supplies the source `u - v` with the graph-norm bound. -/
theorem domain_unit_resolvent {d : ℕ} {L : Vec d → PathLaw d} {G : Opens (Vec d)}
    {u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))} (h : HasPathGeneratorValue L G u v) :
    Interfaces.Killedgraph.isKilledGraphResolvent L G 1 (u - v) u ∧ ‖u - v‖ ≤ ‖u‖ + ‖v‖ := by
  exact ⟨by simpa only [Interfaces.Killedgraph.isKilledGraphResolvent, one_smul,
    sub_sub_cancel] using h, norm_sub_le _ _⟩

/-- A uniform local gradient bound supplies the uniform local graph-norm estimate. -/
theorem domain_subcritical_cutoff {d : ℕ} {s : ℝ} (hs : s ≤ 1)
    (zeta : 𝓓((⊤ : Opens (Vec d)), ℝ)) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : Opens (Vec d)), tsupport (⇑zeta) ⊆ (G : Set (Vec d)) →
      ∀ (u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))),
        hasDomainGradientSobolevNormLE (s - 1) (fun x => zeta x * u x) (C * ‖u - v‖) →
        HasSobolevNormLE s (fun x => zeta x * u x) (K * (‖u‖ + ‖v‖)) := by
  obtain ⟨B, hB, hbound⟩ := domain_cutoff_bound zeta
  refine ⟨B + C, add_nonneg hB hC, fun G hz u v h => ?_⟩
  obtain ⟨w, hw, hwB⟩ := domain_cutoff_l2 hz u hB hbound
  obtain ⟨w, p, hw, hp, hn⟩ := domain_bound_of_gradient hs h w hw hwB
  refine ⟨w, p, hw, hp, hn.trans ?_⟩
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hB)
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC)

/-- The analogous graph-norm estimate for zero extension has its own constant. -/
theorem domain_subcritical_zero_extension {d : ℕ} {s : ℝ} (hs : s ≤ 1)
    {G : Opens (Vec d)} {C : ℝ} (hC : 0 ≤ C)
    {u v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))}
    (h : hasDomainGradientSobolevNormLE (s - 1) ((G : Set (Vec d)).indicator (⇑u)) (C * ‖u - v‖)) :
    HasSobolevNormLE s ((G : Set (Vec d)).indicator (⇑u)) ((1 + C) * (‖u‖ + ‖v‖)) := by
  let w := CurrentOperatorLimit.oplimitZeroExtendL2 G.isOpen.measurableSet u
  obtain ⟨v', p, hv', hp, hn⟩ := domain_bound_of_gradient hs h w
    (CurrentOperatorLimit.oplimitZeroExtendL2_ae G.isOpen.measurableSet u)
    (CurrentOperatorLimit.norm_oplimitZeroExtendL2 G.isOpen.measurableSet u).le
  refine ⟨v', p, hv', hp, hn.trans ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add (le_add_of_nonneg_right (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hC)

end SpontaneousStochasticity.DomainTheorem
