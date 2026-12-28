module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.CurrentResults.Interfaces.Cells
public import SpontaneousStochasticity.Modulus.ShellGrowth
import SpontaneousStochasticity.Deductions.Pairing.Intrinsic
import SpontaneousStochasticity.Deductions.Pairing.Divergence
import SpontaneousStochasticity.Shell.Actions
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # The graph current and its intrinsic dissipation in Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Pairing

open CurrentResults
open Algsuperdiff.Frozen.Assumptions Cellprob Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

open Set Modulus Homogenization.Book.Ch02
variable {d : ℕ} {γ : ℝ}

private theorem negate_twice (j : ShellSequence d) :
    ShellField.negateSequence (ShellField.negateSequence j) = j := by
  funext n
  apply ShellField.ext
  intro x
  simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

/-- Intersect a full event with its reflection before selecting a graph element. -/
private theorem signed_event {c : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ c P) {E : Set (ShellSequence d)} (hm : MeasurableSet E)
    (hp : E ∈ ae P.toMeasure) :
    ∃ B, B ⊆ E ∧ SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 := by
  have hn := Shell.measurePreserving_negate hP
  have hB := hm.inter (hm.preimage hn.measurable)
  refine ⟨_, Set.inter_subset_left, fun j => ?_, hB,
    (mem_ae_iff_prob_eq_one hB).mp (inter_mem hp (hn.quasiMeasurePreserving.tendsto_ae hp))⟩
  change (ShellField.negateSequence j ∈ E ∧
    ShellField.negateSequence (ShellField.negateSequence j) ∈ E) ↔
      (j ∈ E ∧ ShellField.negateSequence j ∈ E)
  rw [negate_twice, and_comm]

/-- Lemma 10.9(ii) and the existence and uniqueness of the pairing in (iii). -/
theorem graphPairing (hbounds : graphBoundsStmt) (hgradient : localGradientStmt)
    (hstream : ∀ {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
      ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (j : OmegaReg d gamma) (A : ℝ), omegaRegWitness j.1 gamma A →
        (∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, vecNorm x < R → vecNorm y < R →
          let r := vecNorm (x - y)
          0 < r → r ≤ 1 / 2 →
          matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j y) ≤
            C * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma * Real.sqrt (Real.log (1 / r))) ∧
        (∀ x : Vec d, matrixOperatorNorm (anchoredStream hg j x) ≤
          C * A * Real.sqrt (1 + vecNorm x)) ∧
        (∀ (U : Set (Vec d)) [CompactSpace (closure U)] (m : ℤ) (R : ℝ), 1 ≤ R →
          ∀ x y : closure U, vecNorm x.1 < R → vecNorm y.1 < R →
          let r := vecNorm (x.1 - y.1)
          0 < r → r ≤ 1 / 2 →
          matrixOperatorNorm (CoarseObservables.localCutoff U m j.1 x -
            CoarseObservables.localCutoff U m j.1 y) ≤
            C * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma * Real.sqrt (Real.log (1 / r))))
    (hseries : ∀ {d : ℕ} {gamma : ℝ}
        (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma),
        TendstoLocallyUniformly
          (fun N : ℕ => fun x : Vec d => ∑ m ∈ Finset.range N, j.1 (- (m : ℤ)) x)
          (fun x : Vec d => ∑' m : ℕ, j.1 (- (m : ℤ)) x) atTop ∧
        TendstoLocallyUniformly
          (fun N : ℕ => fun x : Vec d =>
            ∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0))
          (fun x : Vec d => ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)) atTop) : graphPairingStmt := by
  have hs : StreamBounds := ⟨hseries, hstream⟩
  intro d _ hd c hc
  obtain ⟨A, B, _, hB, hgrad⟩ := hgradient d hd
  obtain ⟨g₁, h₁⟩ := hgrad c hc
  obtain ⟨g₂, h₂⟩ := hbounds d hd c hc
  refine ⟨⟨min g₁.1 g₂.1, lt_min g₁.2.1 g₂.2.1,
    (min_le_left _ _).trans g₁.2.2⟩, ?_⟩
  intro γ h P hP hg S hS L hL
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.mp h.2
  obtain ⟨E₁, hm₁, hp₁, _, he₁⟩ := h₁ γ ⟨h.1, hg₁⟩ P hP
  obtain ⟨E₂, hsub, _, hm₂, hp₂, he₂⟩ := h₂ γ ⟨h.1, hg₂⟩ P hP S hS L hL
  obtain ⟨E, hE, hsign, hm, hp⟩ := signed_event hP (hm₁.inter hm₂)
    (inter_mem ((mem_ae_iff_prob_eq_one hm₁).mpr hp₁) ((mem_ae_iff_prob_eq_one hm₂).mpr hp₂))
  refine ⟨E, fun _ hj => hsub (hE hj).2, hsign, hm, hp, ?_⟩
  intro j hj
  obtain ⟨hj₁, hj₂⟩ := hE hj
  let k : OmegaReg d γ := ⟨j.1, hS j.2⟩
  obtain ⟨hcube, hcut, hunit⟩ := he₂ j hj₂
  refine ⟨hcube, hcut, ?_⟩
  intro G hG u v hu
  have ha := hunit G hG u v hu
  have hsob := localizedBound hcut hG u v hu
  refine ⟨ha, ⟨smooth hs hg k u hsob, localized hs hg k u hsob, ?_⟩,
    intrinsic hs hg k u v hsob⟩
  let a := 5 * γ / 4
  have hga : γ < a := by dsimp only [a]; linarith only [hg.1]
  have hsmall : a ≤ 1 / 2 := by dsimp only [a]; linarith only [hg.2]
  obtain ⟨K, _, hK, hbounds'⟩ := he₁ k hj₁ a 1 hga hsmall one_pos
  refine divergence hs hg k K (A a) (B a) (hB a) ?_ hK hG u v ha hsob
  intro i M
  obtain ⟨hl, hu'⟩ := dyadic_interval i
  exact hbounds' i (cellDyadicViscosity i) hl hu' false M

end SpontaneousStochasticity.Deductions.Pairing
