module

public import SpontaneousStochasticity.Deductions.InterfacesSelection
public import SpontaneousStochasticity.Deductions.Polarity.Modulus
public import SpontaneousStochasticity.Interfaces.Occupation
public import SpontaneousStochasticity.Interfaces.Pathmod
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Deductions.Polarity.Invariant
import SpontaneousStochasticity.Deductions.Polarity.Hitting
import SpontaneousStochasticity.Event.Hull
import SpontaneousStochasticity.Deductions.Chain.Viscous
import SpontaneousStochasticity.Deductions.Invariance.Sample
import SpontaneousStochasticity.PathModulus.HolderFromLog
import SpontaneousStochasticity.SelectionGrid.CubeLimits

/-! # Point polarity and atomlessness for the selected path families -/

public section

namespace SpontaneousStochasticity.Deductions.Polarity

open Algsuperdiff.Frozen.Assumptions Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Event Interfaces.Lpselect Interfaces.Occupation
open Interfaces.Markov Interfaces.Pathmod Interfaces.Tight PathResults
open scoped ENNReal NNReal Topology

private theorem markov_of_grid (hs : sampleSelectionStmt) (ht : gridTightStmt)
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ c : ℝ} (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (hc : c ∈ Ioc (0 : ℝ) 1) {k : ℕ → ℕ}
    (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    {P : ProbabilityMeasure (ShellSequence d)} {B : Set (ShellSequence d)}
    (hB : Interfaces.Closed.isClosedCubeEvent hd hg P B)
    (j : OmegaReg d γ) (hj : j.1 ∈ B) (hgrid : gridBounds hd hg c k j)
    (L : Family d) (hL : isSelectedPathLaw hd hg j L) :
    Continuous L ∧ ∃ K : SubMarkovKernelSemigroup (Vec d), IsStrongMarkovPathFamily L K := by
  have hkill := SelectionGrid.gridKilledResolventsConverge hd hg hB j hj
  have hT := ht d hd γ hg c k hc hk j hgrid false
  obtain ⟨L', K, hL', _, hC, hM, _, _⟩ := hs d hd γ hg j hkill hT
  have he : L' = L := funext fun x =>
    tendsto_nhds_unique' Closed.closedCube_positiveViscosity_neBot (hL' x) (hL x)
  subst L'
  exact ⟨hC, K, hM⟩

private theorem holder_of_grid {d : ℕ} (hd : 2 ≤ d) {γ c : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (hc : c ∈ Ioc (0 : ℝ) 1)
    {k : ℕ → ℕ} (hk : ∀ N : ℕ, 1 ≤ N → isLimitGridGap d c N (k N))
    (j : OmegaReg d γ) (hgrid : gridBounds hd hg c k j)
    (L : Family d) (hL : isSelectedPathLaw hd hg j L)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1 / (2 - γ)) :
    ∀ T x, ∀ᵐ w ∂(L x).toMeasure, ∃ H ≥ (0 : ℝ), w ∈ holderPaths T α H := by
  obtain ⟨C, hC, hmod⟩ := logarithmic_of_grid hd hg hc.1 hc.2
  intro T x
  filter_upwards [hmod k hk j hgrid false L hL T x] with w hw
  obtain ⟨δ₀, hδ₀, hw⟩ := hw
  exact PathModulus.pathModulus_holder_of_logarithmic w T hC.le hα hα' hδ₀ hw

private theorem signCore {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) {S : Set (ShellSequence d)} (hS : MeasurableSet S)
    (hfull : P.toMeasure S = 1) :
    let B := S ∩ ShellField.negateSequence ⁻¹' S
    SignInvariant B ∧ MeasurableSet B ∧ P.toMeasure B = 1 := by
  intro B
  have hμ := Shell.measurePreserving_negate hP
  have hB : MeasurableSet B := hS.inter (hμ.measurable hS)
  have he : ∀ᵐ j ∂P.toMeasure, j ∈ S := (mem_ae_iff_prob_eq_one hS).mpr hfull
  refine ⟨?_, hB, (mem_ae_iff_prob_eq_one hB).mp
    (he.and (hμ.quasiMeasurePreserving.ae he))⟩
  have hinv (j : ShellSequence d) :
      ShellField.negateSequence (ShellField.negateSequence j) = j := by
    funext n
    apply ShellField.ext
    intro x
    simp only [ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]
  intro j
  change (ShellField.negateSequence j ∈ S ∧ ShellField.negateSequence
    (ShellField.negateSequence j) ∈ S) ↔
      (j ∈ S ∧ ShellField.negateSequence j ∈ S)
  rw [hinv]
  exact and_comm

/-- Proposition 2.9(iv) on a sign-invariant full restriction of any supplied
selection event. The restriction is common to all starts and target points. -/
theorem polarEvent (he : exitGridStmt) (hlat : latticeStmt) (hi : iteratesStmt)
    (hs : sampleSelectionStmt) (ht : gridTightStmt)
    (hOcc : occupationModulusIStmt) (hnull : nullAtLimitStmt)
    (hdual : dualityStmt) : polarEventStmt := by
  intro d hd cstar hcstar
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g₁, he⟩ := he d hd cstar hcstar
  obtain ⟨κ, hκ, g₂, hlat⟩ := hlat d cstar hd hcstar
  refine ⟨⟨min g₁.1 g₂.1, lt_min g₁.2.1 g₂.2.1, (min_le_left _ _).trans g₁.2.2⟩, ?_⟩
  intro γ hγ P hP hg A hA L hL
  obtain ⟨hγ₁, hγ₂⟩ := le_min_iff.mp hγ.2
  obtain ⟨c, k, hc, hk, hex⟩ := he γ ⟨hγ.1, hγ₁⟩
  obtain ⟨G, X, hGrid⟩ := hex P hP
  obtain ⟨E, hEm, hEp, hEr, hEl⟩ := hlat γ ⟨hγ.1, hγ₂⟩ P hP
  let p := κ / (4 * (d : ℝ))
  have hp : 0 < p := by
    have := hκ.1
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [p]
    positivity
  have hClosed := hi d hd γ hg p hp P E hEm hEp hEr hEl
  let S := A ∩ E ∩ gridEvent G X k
  have hSm : MeasurableSet S := (hL.2.1.inter hEm).inter hGrid.2.2.1
  have hAae : ∀ᵐ j ∂P.toMeasure, j ∈ A :=
    (mem_ae_iff_prob_eq_one hL.2.1).mpr hL.2.2.1
  have hEae : ∀ᵐ j ∂P.toMeasure, j ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).mpr hEp
  have hGae : ∀ᵐ j ∂P.toMeasure, j ∈ gridEvent G X k :=
    (mem_ae_iff_prob_eq_one hGrid.2.2.1).mpr hGrid.2.2.2.1
  have hSp : P.toMeasure S = 1 :=
    (mem_ae_iff_prob_eq_one hSm).mp ((hAae.and hEae).and hGae)
  let B := S ∩ ShellField.negateSequence ⁻¹' S
  obtain ⟨hBs, hBm, hBp⟩ := signCore hP hSm hSp
  have hBA : B ⊆ A := fun _ h => h.1.1.1
  have hBE : B ⊆ E := fun _ h => h.1.1.2
  have hBr : B ⊆ OmegaReg d γ := hBA.trans hA
  let W (b : B) : Family d := L ⟨b.1, hBA b.2⟩
  have hselected := Invariance.canonical_selected hd hg hL
  have hW : selectedOnEvent hd hg hBr W := fun b => hselected ⟨b.1, hBA b.2⟩
  have hGr (b : B) : gridBounds hd hg c k (⟨b.1, hBr b.2⟩ : OmegaReg d γ) :=
    hGrid.2.2.2.2 _ b.2.1.2
  have hMarkov (b : B) := markov_of_grid hs ht hd hg hc hk hClosed
    ⟨b.1, hBr b.2⟩ (hBE b.2) (hGr b) (W b) (hW b)
  obtain ⟨α, ha, had, ha'⟩ := exists_polarity_exponent hd hg
  refine ⟨B, hBA, hBs, hBm, hBp, ?_⟩
  intro j hj
  let b : B := ⟨j.1, hj⟩
  let b' : B := ⟨ShellField.negateSequence j.1, (hBs j.1).mpr hj⟩
  obtain ⟨hcont, K, hM⟩ := hMarkov b
  obtain ⟨_, K', hM'⟩ := hMarkov b'
  have hInv := invariant_of_occupation hd hg hBr hBE hClosed W hW hOcc b b' rfl hM hM' hdual
  have hHolder := holder_of_grid hd hg hc hk ⟨b.1, hBr b.2⟩ (hGr b) (W b) (hW b) ha ha'
  have hPola (x : Vec d) := polarity_of_holder hd hM hInv hcont had hHolder x
    (fun Z hm hz => hnull d hd γ hg ⟨b.1, hBr b.2⟩ p hp
      (hEl _ (hBE b.2)) (W b) (hW b) x Z hm hz)
  exact ⟨fun x T hT w => ((hPola x).2 T hT).2 w, fun x y => (hPola x).1 y⟩

end SpontaneousStochasticity.Deductions.Polarity
