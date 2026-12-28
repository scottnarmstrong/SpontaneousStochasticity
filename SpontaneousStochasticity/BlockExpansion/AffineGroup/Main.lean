module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Groups
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.BlockExpansion.AffineGroup.Deterministic
import SpontaneousStochasticity.BlockExpansion.AffineGroup.Random
import SpontaneousStochasticity.ABKHomogenization.Size
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import SpontaneousStochasticity.Energy.Kernels

/-! # Affine comparison with one slope on each group of cells -/

public section

namespace SpontaneousStochasticity.BlockExpansion

open MeasureTheory Homogenization Interfaces.Common
open scoped ENNReal

namespace AffineGroup

private theorem scale_range {γ R : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1/32)
    (hR : 0 < R) {h : ℤ} (hh : 0 ≤ h) (hlen : (h : ℝ) ≤ (Real.sqrt γ)⁻¹) :
    (h : ℝ) ≤ γ⁻¹ ∧ R * Real.sqrt γ * h ≤ R ∧
      Real.sqrt γ + (3 : ℝ)^(-(h : ℝ)/2) ≤ 2 := by
  have hh' : 0 ≤ (h : ℝ) := by exact_mod_cast hh
  have h1 : γ ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith only [hγ,hγ'])
  have h2 : Real.sqrt γ ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by linarith only [hγ'])
  have h3 : (3 : ℝ)^(-(h : ℝ)/2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hh'])
  refine ⟨hlen.trans (inv_anti₀ hγ h1), ?_, by linarith only [h2,h3]⟩
  refine (mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ R * Real.sqrt γ)).trans_eq ?_
  rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hγ).ne', mul_one]

private theorem ratio (d : ℕ) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ η : ℝ, 0 < η ∧ ∀ γ : ℝ, 0 < γ → γ ≤ η →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m h : ℤ), 0 ≤ h → (h : ℝ) ≤ γ⁻¹ →
      (effectiveDiffusivity P hP (m+h) ν : ℝ) / (effectiveDiffusivity P hP m ν : ℝ) ≤ 6 := by
  obtain ⟨η,hη,_,hsize⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hc
  refine ⟨η,hη,?_⟩
  intro γ hγ hγη P hP ν m h hh hlen
  have he := ((hsize γ hγ hγη P hP (m+h) ν).2.1 m (by omega)).2
  rw [add_sub_cancel_left] at he
  have hh' := (mul_le_mul_of_nonneg_left hlen hγ.le).trans_eq (mul_inv_cancel₀ hγ.ne')
  exact he.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hh')
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num))

end AffineGroup

open AffineGroup

/-- Proposition 5.3, Step 3. Every normalized pair admits an affine
Dirichlet comparison on all cells of the group with a single bounded slope.
The random error and the local multipliers work for all pairs simultaneously. -/
theorem affineGroup (hshell : shellMomentsStmt) (hfields : cutoffFieldsStmt)
    (hsk : smoothSkewStmt) (hCac : cutoffCaccioppoliStmt) (hloc : localEstimatesStmt) :
    affineGroupStmt := by
  intro d cstar hc hd R hR
  let : NeZero d := ⟨by omega⟩
  obtain ⟨ζ,hζ⟩ := Energy.exists_block_radial_kernel d
  obtain ⟨C₀,δ,_,hδ,_,hbδ,hlocal⟩ := hloc d cstar hc hd R hR ζ hζ
  obtain ⟨η,hη,hratio⟩ := ratio d cstar hc
  obtain ⟨τ,hτ,hτ',hrandom⟩ := random_bound hshell hfields d cstar hc hd
  obtain ⟨C,hC,hC₀,hdet⟩ := deterministic hsk hCac d hd R C₀ ζ hζ
  refine ⟨C,min τ (min η δ),hC,lt_min hτ (lt_min hη hδ),(min_le_left _ _).trans hτ',?_⟩
  intro k l hk hl
  obtain ⟨K,hK,hsample⟩ := hdet k l hk hl
  let w := (k+l).toNat
  have hw : (w : ℤ) = k+l := Int.toNat_of_nonneg (by omega)
  obtain ⟨A,hA,hmajor⟩ := hrandom w
  refine ⟨K*A^4,by positivity,?_⟩
  intro γ hγ hγ₀ P hP ν m h hh hlen x G hG hUV
  obtain ⟨hγτ,hγη,hγδ⟩ := (show γ ≤ τ ∧ γ ≤ η ∧ γ ≤ δ by simpa only [le_min_iff] using hγ₀)
  obtain ⟨_,_,_,_,_,hR₁,_⟩ := hR
  have hR₀ := zero_lt_one.trans_le hR₁
  obtain ⟨hlen',hβh,hε⟩ := scale_range hγ (hγτ.trans hτ') hR₀ (by omega) hlen
  have hβ : 0 < R * Real.sqrt γ := by positivity
  have hβ' := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγδ) hR₀.le).trans hbδ
  have hst := hratio γ hγ hγη P hP ν m h (by omega) hlen'
  have hg (y) (hy : y ∈ G) : OnGrid (m-1) y ∧ y ∈ cube x (m+w+1) := by
    obtain ⟨hy₁,hy₂⟩ := (hG.2 y).mp hy
    exact ⟨hy₁,nested x (by omega : m+k ≤ m+w+1) hy₂⟩
  obtain ⟨Y,hY,hY₁,hye⟩ := hmajor γ hγ hγτ P hP ν m h (by omega) hlen' x G hg
  rw [show m+w = m+k+l by omega] at hye
  choose M D _ _ hMD hM _ he using hlocal γ hγ hγδ P hP m ν
  let ε := Real.sqrt γ + (3 : ℝ)^(-(h : ℝ)/2)
  have heps : 0 < ε := by unfold ε; positivity
  let E := fun ω => K * ((ε * Y ω) * Y ω ^ 3)
  refine ⟨E,M,?_,hY.fourth hK.le ε heps.le,?_,?_⟩
  · intro ω
    have := hY.pos ω
    unfold E
    positivity
  · intro y _
    exact ⟨fun ω => (hMD y ω).1, (hM y).trans (ENNReal.ofReal_le_ofReal hC₀)⟩
  intro β s t V
  have hwreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hwreg, hye, (ae_ball_iff G.countable_toSet).mpr (fun y _ => he y)]
    with ω hω hbound hcell
  intro b f F hp htop
  have hy := hY.pos ω
  have hr : (3 : ℝ)^(-(h : ℝ)/2) ≤ ε * Y ω :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg γ)).trans (le_mul_of_one_le_right heps.le (hY₁ ω))
  have hs : Real.sqrt γ * Y ω ≤ ε * Y ω :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hy
  obtain ⟨hz,hd₁,hd₂⟩ := hbound.2 b
  exact hsample hP hγ ν m h (by omega) β hβ hβ' hβh x G hG ⟨ω,hω⟩ (ε * Y ω) (Y ω)
    hr (hY₁ ω) (mul_le_mul_of_nonneg_right hε hy) hst hUV
    (hbound.1.trans (ENNReal.ofReal_le_ofReal hs)) b hz (hd₁.trans hs)
    (fun y hy' => (hd₂ y hy').trans hs) (fun y => M y ω) (fun y => D y ω)
    (fun y hy' => ⟨(hMD y ω).1,hcell y hy' b⟩) f F hp htop

end SpontaneousStochasticity.BlockExpansion
