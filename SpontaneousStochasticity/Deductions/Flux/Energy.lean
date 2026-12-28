module

public import SpontaneousStochasticity.Diffstat.FullGradient
public import SpontaneousStochasticity.Deductions.Flux.Testing
import SpontaneousStochasticity.BlockExpansion.Stationary.Flux

/-! # Difference estimate, uniqueness and energy

For two arbitrary stationary solutions of the same slope we test their flux
difference on the difference of the potential parts. At equal viscosities
the estimate gives uniqueness before any solution has been chosen.
-/

public section

namespace SpontaneousStochasticity.Deductions.Flux

open MeasureTheory Homogenization Grad Filter BlockExpansion
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {γ cstar ρ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {κ : ShellSequence d → Vec d → Mat d}

open Diffstat Algsuperdiff.Frozen.Assumptions

private theorem skewFlux_inner_sub_sub
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν₁ ν₂ : ℝ) (G₁ G₂ : ShellSequence d → HilbertVec d) (ω : ShellSequence d) :
    let D := G₂ ω - G₁ ω
    ⟪shellSkewFlux ν₂ κ G₂ ω - shellSkewFlux ν₁ κ G₁ ω, D⟫_ℝ =
      (ν₂ - ν₁) * ⟪G₂ ω, D⟫_ℝ + ν₁ * ⟪D, D⟫_ℝ := by
  intro D
  have he : shellSkewFlux ν₂ κ G₂ ω - shellSkewFlux ν₁ κ G₁ ω =
      ((ν₂ - ν₁) • G₂ ω + ν₁ • D) + shellSkewOperator κ ω D := by
    change (ν₂ • G₂ ω + shellSkewOperator κ ω (G₂ ω)) -
      (ν₁ • G₁ ω + shellSkewOperator κ ω (G₁ ω)) = _
    dsimp only [D]
    rw [map_sub, sub_smul, smul_sub]
    abel
  rw [he, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_shellSkewOperator_self_eq_zero hκ, add_zero]

/-- The subtraction estimate for two solutions, with no choice of representative
other than the usual almost everywhere representatives in L². -/
theorem differenceBound (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν₁ ν₂ : ℝ) (e : Vec d)
    {F₁ F₂ : ShellGradientL2 P}
    (h₁ : IsShellStationaryGradient P (fun ω => ν₁ • (1 : Mat d) + κ ω 0) e F₁)
    (h₂ : IsShellStationaryGradient P (fun ω => ν₂ • (1 : Mat d) + κ ω 0) e F₂) :
    let G₁ := stationaryFullGradient P e F₁
    let G₂ := stationaryFullGradient P e F₂
    ν₁ * ‖G₂ - G₁‖ ≤ |ν₂ - ν₁| * ‖G₂‖ := by
  intro G₁ G₂
  let V := G₂ - G₁
  have hV : V = F₂ - F₁ := add_sub_add_left_eq_sub _ _ _
  have hv : V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ := by
    rw [hV]
    exact Submodule.sub_mem _ h₂.1 h₁.1
  let g₁ (ω : ShellSequence d) := HilbertVec.ofVec e + F₁ ω
  let g₂ (ω : ShellSequence d) := HilbertVec.ofVec e + F₂ ω
  let J := shellSkewFlux ν₂ κ g₂ - shellSkewFlux ν₁ κ g₁
  have hJ : SolenoidalRealization P J := solenoidalSub
    (Stationary.solenoidal_of_stationary hP hκ h₂)
    (Stationary.solenoidal_of_stationary hP hκ h₁)
  have he : (fun ω => ⟪J ω, V ω⟫_ℝ) =ᵐ[P.toMeasure] fun ω =>
      (ν₂ - ν₁) * ⟪G₂ ω, V ω⟫_ℝ + ν₁ * ⟪V ω, V ω⟫_ℝ := by
    filter_upwards [ae_stationaryFullGradient_apply e F₁, ae_stationaryFullGradient_apply e F₂,
      Lp.coeFn_sub G₂ G₁] with ω ha hb hc
    have hD : V ω = g₂ ω - g₁ ω := hc.trans (congrArg₂ Sub.sub hb ha)
    change ⟪J ω, V ω⟫_ℝ = (ν₂ - ν₁) * ⟪G₂ ω, V ω⟫_ℝ + ν₁ * ⟪V ω, V ω⟫_ℝ
    rw [hD, hb]
    exact skewFlux_inner_sub_sub hκ ν₁ ν₂ g₁ g₂ ω
  have hi := (L2.integrable_inner (𝕜 := ℝ) G₂ V).const_mul (ν₂ - ν₁)
  have hi' := (L2.integrable_inner (𝕜 := ℝ) V V).const_mul ν₁
  have hz := singleTest ht hP hv hJ (fun p hp hlt =>
    (fluxMoment hκ ν₂ e F₂ p hp hlt).sub (fluxMoment hκ ν₁ e F₁ p hp hlt))
    ((hi.add hi').congr he.symm)
  rw [integral_congr_ae he, integral_add hi hi', integral_const_mul,
    integral_const_mul, ← L2.inner_def, ← L2.inner_def, real_inner_self_eq_norm_sq] at hz
  change ν₁ * ‖V‖ ≤ _
  rcases eq_or_lt_of_le (norm_nonneg V) with hv | hv
  · rw [← hv, mul_zero]
    exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
  · apply le_of_mul_le_mul_right _ hv
    calc
      ν₁ * ‖V‖ * ‖V‖ = -((ν₂ - ν₁) * ⟪G₂, V⟫_ℝ) := by
        rw [mul_assoc, ← pow_two]
        linarith only [hz]
      _ ≤ |ν₂ - ν₁| * |⟪G₂, V⟫_ℝ| := by
        rw [← abs_mul]
        exact neg_le_abs _
      _ ≤ |ν₂ - ν₁| * ‖G₂‖ * ‖V‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm G₂ V) (abs_nonneg _)

/-- For equal viscosities the difference has zero L² norm. -/
theorem unique (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : ℝ) (hν : 0 < ν)
    (e : Vec d) {F H : ShellGradientL2 P}
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hH : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e H) :
    F = H := by
  have h := differenceBound ht hP hκ ν ν e hH hF
  change ν * ‖stationaryFullGradient P e F - stationaryFullGradient P e H‖ ≤ _ at h
  rw [stationaryFullGradient, stationaryFullGradient, add_sub_add_left_eq_sub,
    sub_self, abs_zero, zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right h hν) (norm_nonneg _)))

/-- The weak limit of the truncated equations is the unique stationary
correction in the full potential space. -/
theorem existsUnique_stationaryCorrection (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    ∃! F : ShellGradientL2 P,
      IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F := by
  obtain ⟨F, _, _, hF, _⟩ := exists_shell_stationary_gradient hP
    ⟨MeasurableSpace.pi, le_rfl⟩ (fun y => ShellField.measurable_translateSequence y)
    hκ ((measurable_pi_apply (0 : Vec d)).comp hκ.1) ν.1 ν.2 e
  exact ⟨F, hF, fun _ h => unique ht hP hκ ν.1 ν.2 e h hF⟩

/-- Choose the correction from the truncated construction and flux-test uniqueness. -/
@[expose] noncomputable def fluxCorrection (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    ShellGradientL2 P :=
  (existsUnique_stationaryCorrection ht hP hκ ν e).exists.choose

/-- The chosen correction belongs to the potential space and solves the stationary equation. -/
theorem solution (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e
      (fluxCorrection ht hP hκ ν e) :=
  (existsUnique_stationaryCorrection ht hP hκ ν e).exists.choose_spec

/-- Testing on the correction yields the mean energy identity. Skew symmetry
reduces the product to an L² square and a constant paired with the flux. -/
theorem energy (ht : fluxTestStmt) (hP : ShellLaw d γ cstar P)
    (hκ : Blocks.IsStationarySkewField P κ ρ) (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F) :
    let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    ν * (∫ ω, ‖G ω‖ ^ 2 ∂P.toMeasure) =
      ⟪HilbertVec.ofVec e, ∫ ω, shellSkewFlux ν κ G ω ∂P.toMeasure⟫_ℝ := by
  let E := HilbertVec.ofVec e
  let G (ω : ShellSequence d) := E + F ω
  let J := shellSkewFlux ν κ G
  have hG : MemLp G 2 P.toMeasure := (memLp_const E).add (Lp.memLp F)
  have hJ : Integrable J P.toMeasure := Stationary.flux_integrable hκ ν e F
  have hsq := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have he : (fun ω => ⟪J ω, F ω⟫_ℝ) =
      fun ω => ν * ‖G ω‖ ^ 2 - ⟪E, J ω⟫_ℝ := by
    funext ω
    have hs : ⟪J ω, G ω⟫_ℝ = ν * ‖G ω‖ ^ 2 := by
      unfold J shellSkewFlux
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        inner_shellSkewOperator_self_eq_zero hκ, add_zero]
    rw [← hs, real_inner_comm (J ω) E]
    change _ = ⟪J ω, E + F ω⟫_ℝ - _
    rw [inner_add_right, add_sub_cancel_left]
  have hi : Integrable (fun ω => ⟪J ω, F ω⟫_ℝ) P.toMeasure := by
    rw [he]
    exact (hsq.const_mul ν).sub (hJ.const_inner E)
  have hz := singleTest ht hP hF.1 (Stationary.solenoidal_of_stationary hP hκ hF)
    (fluxMoment hκ ν e F) hi
  change (∫ ω, ⟪J ω, F ω⟫_ℝ ∂P.toMeasure) = 0 at hz
  rw [he, integral_sub (hsq.const_mul ν) (hJ.const_inner E), integral_const_mul,
    integral_inner hJ] at hz
  exact sub_eq_zero.mp hz

end SpontaneousStochasticity.Deductions.Flux
