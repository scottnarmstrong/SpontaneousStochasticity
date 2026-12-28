module

public import SpontaneousStochasticity.Deductions.Interfaces
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Limits.Operators
import SpontaneousStochasticity.CurrentResults.Limits.Diagonal
import SpontaneousStochasticity.CurrentResults.Limits.Trials
import SpontaneousStochasticity.CurrentResults.Relaxation.Identity
import SpontaneousStochasticity.CurrentResults.Relaxation.Generator
import SpontaneousStochasticity.Killedgraph.Dirichlet
import SpontaneousStochasticity.Shell.Actions
import SpontaneousStochasticity.Yaglom.Surface.Basic

/-! # The relaxed formula on the common signed event -/

public section

namespace SpontaneousStochasticity.Deductions.Relaxation

open SpontaneousStochasticity.CurrentResults SpontaneousStochasticity.CurrentResults.Limits
open SpontaneousStochasticity.CurrentResults.Relaxation
open Algsuperdiff.Frozen.Assumptions Filter MeasureTheory Homogenization Yaglom UniformRates
open Interfaces.Closed Interfaces.Killedgraph Smoothrate
open scoped ENNReal Topology

private theorem signed_intersection {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) {B E : Set (ShellSequence d)}
    (hs : SignInvariant B) (hm : MeasurableSet B) (hp : P.toMeasure B = 1)
    (hEm : MeasurableSet E) (hEp : P.toMeasure E = 1) :
    let S := B ∩ (E ∩ ShellField.negateSequence ⁻¹' E)
    SignInvariant S ∧ MeasurableSet S ∧ P.toMeasure S = 1 := by
  intro S
  have hn := Shell.measurePreserving_negate hP
  have hnm := hEm.preimage hn.measurable
  have hnp := (hn.measure_preimage hEm.nullMeasurableSet).trans hEp
  have hSm : MeasurableSet S := hm.inter (hEm.inter hnm)
  refine ⟨fun j => ?_, hSm, (mem_ae_iff_prob_eq_one hSm).mp ?_⟩
  · have he : ShellField.negateSequence (ShellField.negateSequence j) = j := by
      funext i
      apply ShellField.ext
      intro x
      simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, hs j, he]
    exact and_congr_right fun _ => and_comm
  · exact inter_mem ((mem_ae_iff_prob_eq_one hm).mpr hp)
      (inter_mem ((mem_ae_iff_prob_eq_one hEm).mpr hEp) ((mem_ae_iff_prob_eq_one hnm).mpr hnp))

variable {d : ℕ} [NeZero d] {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ} {M : ℕ+} {lam : PosReal}

local notation "H" => ScalarL2 (triadicCube d M : Set (Vec d))

private theorem norm_limit (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p)
    (hj : LatticeLimits hd hg p j) (M : ℕ+) (lam : PosReal) :
    ∃ R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d)),
      Tendsto (fun ν => smoothrateViscousOperator hg j 0 ((3 : ℝ) ^ M.val) ν lam)
        rightZero (𝓝 R) := by
  have hc := hj (M.val : ℤ) (fun _ => 0) lam
  have hz : (fun _ : Fin d => (3 : ℝ) ^ ((M.val : ℤ) - 2) * ((0 : ℤ) : ℝ)) = (0 : Vec d) := by
    funext i
    simp only [Int.cast_zero, mul_zero]
    rfl
  dsimp only at hc
  rw [hz] at hc
  simp only [zpow_natCast] at hc
  obtain ⟨_, T, K, hK, _, _, _, hrate⟩ := hc
  refine ⟨T false, tendsto_of_rate (C := K) hp ?_⟩
  intro ν hν
  have hv := ν.2
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hK.le (by positivity))
  intro f hf
  have h := hrate false ν hν
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le (by positivity))).mp
  refine le_trans ?_ h
  refine le_trans ?_ (le_add_self)
  apply le_iSup_of_le f
  apply le_iSup_of_le hf.le
  exact le_of_eq (congrArg (fun y => ENNReal.ofReal ‖y - T false f‖)
    (smoothrateViscousOperator_apply hg j 0 _ ν lam f))

private theorem strong_of_norm {R : H →L[ℝ] H}
    (ht : Tendsto (fun ν => smoothrateViscousOperator hg j 0 ((3 : ℝ) ^ M.val) ν lam)
      rightZero (𝓝 R)) :
    isStrongKilledResolventLimit hg j 0 ((3 : ℝ) ^ M.val) lam R := by
  intro f
  exact (tendsto_apply ht f).congr fun ν => smoothrateViscousOperator_apply hg j 0 _ ν lam f

/-- Proposition 10.5, Steps 1 and 2 on the common event. -/
theorem residualLimits (hres : loadsResidualsStmt) (hlat : latticeStmt) : residualLimitsStmt := by
  intro d _ hd c hc
  obtain ⟨κ, hκ, g, hg⟩ := hlat d c hd hc
  refine ⟨g, ?_⟩
  intro γ h P hP hγ A hA L hL
  obtain ⟨E, hm, hp, _, he⟩ := hg γ h P hP
  obtain ⟨hs, hsm, hsp⟩ := signed_intersection hP hL.1 hL.2.1 hL.2.2.1 hm hp
  refine ⟨_, Set.inter_subset_left, hs, hsm, hsp, ?_⟩
  intro k hk M lam Q space
  let j : OmegaReg d γ := ⟨k.1, hA k.2⟩
  have hpos : 0 < κ / (4 * (d : ℝ)) := div_pos hκ.1 (by positivity)
  obtain ⟨R, ht⟩ := norm_limit hd hpos (he j hk.2.1) M lam
  have hb := dissipation_limit hres hd hγ j M lam ht
  refine ⟨R, strong_of_norm (M := M) (j := j) (lam := lam) ht, hb, ?_⟩
  intro u w ν hv p S
  have hv' := (tendsto_rightZero_iff ν).mpr hv
  exact ⟨trial_lower hres hd hb hv', trial_recovery hres hd hb hv'⟩

/-- Proposition 10.5, including the full adjoint graph and the quantitative gap. -/
theorem relaxedEnergy (hres : loadsResidualsStmt) (hsem : killedSemigroupStmt)
    (hlat : latticeStmt) : relaxedEnergyStmt := by
  intro d _ hd c hc
  obtain ⟨g, hg⟩ := residualLimits hres hlat d hd c hc
  obtain ⟨b, hb⟩ := hsem d hd c hc
  refine ⟨⟨min g.1 b.1, lt_min g.2.1 b.2.1, (min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro γ h P hP hγ A hA L hL
  obtain ⟨B, hBA, hs, hm, hp, hlim⟩ :=
    hg γ ⟨h.1, h.2.trans (min_le_left _ _)⟩ P hP A hA L hL
  obtain ⟨E, _, he, hem, hep, hgraph⟩ :=
    hb γ ⟨h.1, h.2.trans (min_le_right _ _)⟩ P hP A hA L hL
  refine ⟨B ∩ E, fun _ hj => hBA hj.1, fun x => and_congr (hs x) (he x), hm.inter hem,
    (mem_ae_iff_prob_eq_one (hm.inter hem)).mp
      (inter_mem ((mem_ae_iff_prob_eq_one hm).mpr hp) ((mem_ae_iff_prob_eq_one hem).mpr hep)), ?_⟩
  intro j hj M Q space u w Φ
  let k : OmegaReg d γ := ⟨j.1, hA j.2⟩
  obtain ⟨_, _, hR, hAdj⟩ := hgraph j hj.2 M
  have result (lam : PosReal) :
      (Φ : EReal) = (inner ℝ u w : EReal) + ((1 / 2 : ℝ) : EReal) * generatorSup (L j) Q u w ∧
      (∃ x : space, isKilledGraphResolvent (L j) Q lam.1 (lam.1 • u + w) x ∧
        ((2 * lam.1 * ‖u - x‖ ^ 2 : ℝ) : EReal) ≤ (Φ : EReal) - (inner ℝ u w : EReal)) ∧
      ∀ ν : ℕ → PosReal, Tendsto (fun n => (ν n).1) atTop (𝓝 0) →
        let cost := ENNReal.ofReal (lam.1 * ‖u‖ ^ 2 + lam.1⁻¹ * ‖w‖ ^ 2) + 2 * Φ
        (∀ t : ℕ → DirichletTrial Q, WeakTrialLimit t u w →
          cost ≤ liminf (fun n => trialCost hγ k lam (ν n) (t n)) atTop) ∧
        (Φ < ⊤ → ∃ t : ℕ → DirichletTrial Q,
          (∀ n, load lam (t n) = lam.1 • u + w) ∧
          Tendsto (fun n => potential (t n)) atTop (𝓝 u) ∧
          Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w) ∧
          Tendsto (fun n => trialCost hγ k lam (ν n) (t n)) atTop (𝓝 cost)) := by
    obtain ⟨R, hr, hD, steps⟩ := hlim j hj.1 M lam
    obtain ⟨T, ht, _, hf, ha⟩ := hR lam
    have he := Killedgraph.killedgraph_dirichlet_unique hγ k M lam hr ht
    subst T
    have hgen := generator_eq (L := L j) (Q := Q) (R := R) (lam := lam)
      (fun z y => (hAdj z y).symm.trans (by
        have hh := ha (lam.1 • z - y) z
        rw [isKilledGraphResolvent, sub_sub_cancel] at hh
        exact hh)) u w
    have hi := relaxed_identity (hg := hγ) (k := k) (M := M) (lam := lam)
      (u := u) (w := w) (S := residualSup lam R u w) hres hd (steps u w)
    rw [hgen]
    exact ⟨hi.1, ⟨_, (hf _ _).mpr rfl, quantitative_gap lam R u w
      (fun x => (hD.2.2 x).2) hi.1⟩, hi.2⟩
  exact ⟨(result ⟨1, one_pos⟩).1, fun lam => (result lam).2⟩

end SpontaneousStochasticity.Deductions.Relaxation
