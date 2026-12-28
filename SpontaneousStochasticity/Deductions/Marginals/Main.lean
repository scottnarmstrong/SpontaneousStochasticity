module

public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Interfaces.Tailroot
public import SpontaneousStochasticity.Deductions.Marginals.Gaussian
public import SpontaneousStochasticity.Deductions.InterfacesSelection
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Viscous.Assembly.Law

/-! # Non-Gaussian time marginals on the common selection event -/

public section

namespace SpontaneousStochasticity.Deductions.Marginals

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Tailroot Viscous
open scoped ENNReal NNReal Topology

noncomputable section

/-- The intersection of a full measurable event with its sign image is a
sign-invariant full measurable event. -/
theorem sign_intersection {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) {S : Set (ShellSequence d)} (hS : MeasurableSet S)
    (hfull : P.toMeasure S = 1) :
    let B := S ∩ ShellField.negateSequence ⁻¹' S
    SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 := by
  intro B
  have hμ := Shell.measurePreserving_negate hP
  have hB : MeasurableSet B := hS.inter (hμ.measurable hS)
  have he : ∀ᵐ j ∂P.toMeasure, j ∈ S := (mem_ae_iff_prob_eq_one hS).mpr hfull
  refine ⟨?_, hB, (mem_ae_iff_prob_eq_one hB).mp (he.and (hμ.quasiMeasurePreserving.ae he))⟩
  have hinv (j : ShellSequence d) :
      ShellField.negateSequence (ShellField.negateSequence j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  intro j
  change (ShellField.negateSequence j ∈ S ∧ ShellField.negateSequence
    (ShellField.negateSequence j) ∈ S) ↔ (j ∈ S ∧ ShellField.negateSequence j ∈ S)
  rw [hinv]
  exact and_comm

/-- The remark after Theorem 1.3, using the common-event form of the point
polarity assertion of Proposition 2.9(iv). -/
theorem nonGaussian (h_tail : tailsStmt) (h_polar : polarEventStmt) :
    nonGaussianStmt := by
  intro d inst hd cstar hcstar
  obtain ⟨gt, c, C, hc, _, ht⟩ := h_tail d hd cstar hcstar
  obtain ⟨gp, hp⟩ := h_polar d hd cstar hcstar
  let g : {g : ℝ // 0 < g ∧ g ≤ 1 / 32} :=
    ⟨min gt.1 gp.1, lt_min gt.2.1 gp.2.1, (min_le_left _ _).trans gt.2.2⟩
  refine ⟨g, ?_⟩
  intro γ hγ P hP hg A hA L hL
  have hγt : 0 < γ ∧ γ ≤ gt.1 := ⟨hγ.1, hγ.2.trans (min_le_left _ _)⟩
  have hγp : 0 < γ ∧ γ ≤ gp.1 := ⟨hγ.1, hγ.2.trans (min_le_right _ _)⟩
  obtain ⟨_, _, B, hBA, hBm, hBfull, hB⟩ := ht γ hγt P hP (livePathLawFor hd hg)
    (livePathLawFor_isViscousPathFamily hd hg) A hA L hL
  obtain ⟨E, hEA, _, hEm, hEfull, hE⟩ := hp γ hγp P hP A hA L hL
  let S := B ∩ E
  have hSm : MeasurableSet S := hBm.inter hEm
  have hBae : ∀ᵐ j ∂P.toMeasure, j ∈ B := (mem_ae_iff_prob_eq_one hBm).mpr hBfull
  have hEae : ∀ᵐ j ∂P.toMeasure, j ∈ E := (mem_ae_iff_prob_eq_one hEm).mpr hEfull
  have hSfull : P.toMeasure S = 1 := (mem_ae_iff_prob_eq_one hSm).mp (hBae.and hEae)
  let F := S ∩ ShellField.negateSequence ⁻¹' S
  obtain ⟨hFsign, hFm, hFfull⟩ := sign_intersection hP hSm hSfull
  refine ⟨F, fun _ hj => hBA hj.1.1, hFsign, hFm, hFfull, ?_⟩
  intro j hj x t htpos
  have hatom (y : Vec d) : (L j x).toMeasure {w | w t = y} = 0 := by
    apply measure_mono_null _ ((hE j hj.1.2).2 x y)
    intro w hw
    exact ⟨t, htpos, hw⟩
  have hq : 2 < (2 - γ) / (1 - γ) := by
    apply (lt_div_iff₀ (by linarith [hg.2] : 0 < 1 - γ)).mpr
    linarith [hγ.1]
  have htail := hB j.1 hj.1.1 x t htpos
  exact not_gaussian_of_tail_and_atoms (L j x) x t (inviscidSpreadingLength hg hcstar t)
    ((2 - γ) / (1 - γ)) c hq hc hatom htail

end
end SpontaneousStochasticity.Deductions.Marginals
