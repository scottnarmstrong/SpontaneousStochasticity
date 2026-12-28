module

public import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Comparison
public import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Gradient
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Moments
import SpontaneousStochasticity.BlockExpansion.LocalEstimates.Depth
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # One event and two random bounds for all the comparison cubes -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.LocalEstimates

open Homogenization MeasureTheory Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Holderlocal CoarseObservables CutoffRegularity Interfaces.Common

abbrev Locations (d : ℕ) := Option (Grid d)

noncomputable def location (z : Vec d) (m : ℤ) (i : Locations d) :=
  i.elim z (center z m)

abbrev Samples (d : ℕ) := Locations d × Bool

/-- Sums over the finite grid and both signs dominate all individual
bounds. Choose versions only after summing, independently of the moment order. -/
private theorem common_bounds {ι : Type} [Fintype ι] {A D : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ D)
    {X Y : ι → ShellSequence d → ℝ} (hx : ∀ i ω, 0 ≤ X i ω) (hy : ∀ i ω, 0 ≤ Y i ω)
    (hm : ∀ i, Moment P 128 A (X i))
    (hn : ∀ i, ∀ p : ℝ, 1 ≤ p → Moment P p (D*p^2*Real.sqrt γ) (Y i)) :
    ∃ U V : ShellSequence d → ℝ, Measurable U ∧ Measurable V ∧
      (∀ ω, 1 ≤ U ω ∧ 0 ≤ V ω) ∧ Moment P 128 (1 + Fintype.card ι * A) U ∧
      (∀ p : ℝ, 1 ≤ p → Moment P p (Fintype.card ι * D * p^2 * Real.sqrt γ) V) ∧
      ∀ᵐ ω ∂P.toMeasure, ∀ i, X i ω ≤ U ω ∧ Y i ω ≤ V ω := by
  have hm' := moment_add (by norm_num : (1 : ℝ) ≤ 128) zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) ha) (moment_one P (by norm_num)) (moment_sum (by norm_num) ha hm)
  have hn' (p : ℝ) (hp : 1 ≤ p) :=
    moment_sum hp (show 0 ≤ D*p^2*Real.sqrt γ by positivity) (fun i => hn i p hp)
  obtain ⟨U,hu,hU,eu⟩ := measurable_version hm' (b := 1)
    (fun ω => le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hx i ω))
  obtain ⟨V,hv,hV,ev⟩ := measurable_version (hn' 1 le_rfl) (b := 0)
    (fun ω => Finset.sum_nonneg fun i _ => hy i ω)
  refine ⟨U, V, hu, hv, fun ω => ⟨hU ω,hV ω⟩, moment_congr hm' eu, ?_, ?_⟩
  · intro p hp
    rw [mul_assoc (Fintype.card ι : ℝ), mul_assoc (Fintype.card ι : ℝ)]
    exact moment_congr (hn' p hp) ev
  · filter_upwards [eu, ev] with ω h₁ h₂ i
    rw [← h₁, ← h₂]
    exact ⟨(Finset.single_le_sum (f := fun j => X j ω) (fun j _ => hx j ω)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one),
      Finset.single_le_sum (f := fun j => Y j ω) (fun j _ => hy j ω) (Finset.mem_univ i)⟩

noncomputable def weight (d : ℕ) (R C x Z : ℝ) :=
  3*C * Z^2 + (holderConstant d R * x + 1)

theorem weight_nonneg {R C x Z : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hx : 0 ≤ x) :
    0 ≤ weight d R C x Z := by
  unfold weight holderConstant
  positivity

private theorem weight_moment {R C x Z : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hz : 0 ≤ Z) {X Y : ShellSequence d → ℝ}
    (hm : Moment P 128 x X) (hn : Moment P 256 Z Y) :
    Moment P 128 (weight d R C x Z) (fun ω => weight d R C (X ω) (Y ω)) := by
  have hk : 0 ≤ holderConstant d R := by unfold holderConstant; positivity
  exact moment_add (by norm_num) (by positivity) (by positivity)
    (moment_scale (by positivity) (moment_square hz hn))
    (moment_add (by norm_num) (by positivity) zero_le_one (moment_scale hk hm)
      (moment_one P (by norm_num)))

variable [NeZero d]

noncomputable def localWeight (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (m : ℤ) (R C : ℝ) (z : Vec d) (adj : Bool) (ω : ShellSequence d) :=
  weight d R C (holderTileDepthFactor hP ν R m z ω).toReal
    (relativeCoarseEllipticity (originCube d (m+2)) (centeredFamily ν m z adj ω)
      (1/32) (effectiveDiffusivity P hP m ν))

noncomputable def localDefect (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (s : ℝ)
    (z : Vec d) (adj : Bool) (ω : ShellSequence d) :=
  |defect ν m (m+1) s z adj ω| + |defect ν m (m+3) s z adj ω|

def finiteDepths (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (m : ℤ) (R : ℝ) (z : Vec d) (ω : ShellSequence d) : Prop :=
  ∀ k : HolderTiles d m, localCutoffDepth hP ν (1 - R * Real.sqrt γ)
    R m m (holderTileCenter z k) ω ≠ ⊤

/-- Uniform moments and simultaneous bounds for the original center and
the centers of all the tiles used in Lemma 4.13. -/
theorem weights (hfields : cutoffFieldsStmt) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    {R C : ℝ} (hr : isCutoffPairingRegularityConstant d cstar R) (hC : 0 < C) :
    ∃ A B g : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < g ∧ g ≤ 1/32 ∧ R * Real.sqrt g ≤ 1/4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ g →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (z : Vec d),
    ∃ U V : ShellSequence d → ℝ, Measurable U ∧ Measurable V ∧
      (∀ ω, 1 ≤ U ω ∧ 0 ≤ V ω) ∧ Moment P 128 A U ∧
      (∀ p : ℝ, 1 ≤ p → Moment P p (B*p^2*Real.sqrt γ) V) ∧
      ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ ∧ ∀ (i : Locations d) (adj : Bool),
        let y := location z m i
        finiteDepths hP ν m R y ω ∧ localWeight hP ν m R C y adj ω ≤ U ω ∧
          localDefect ν m (effectiveDiffusivity P hP m ν) y adj ω ≤ V ω := by
  obtain ⟨g₁, T, hg₁, hg₁', hcap, hT, ht⟩ := depth_moment d cstar R hr
  obtain ⟨K, g₂, hK, hg₂, _, hk⟩ := hfields d cstar hcstar hd
  obtain ⟨_,_,_,_,_,hR',_⟩ := hr
  have hR := zero_le_one.trans hR'
  let a := weight d R C (T ^ (1/128 : ℝ)) (K * 3^(d*2) * 256^4)
  let b := K * 3^(d*1) + K * 3^(d*3)
  have ha : 0 ≤ a := weight_nonneg hR hC.le (by positivity)
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨1 + Fintype.card (Samples d) * a, Fintype.card (Samples d) * b, min g₁ g₂,
    by positivity, by positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans hg₁',
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hR).trans hcap, ?_⟩
  intro γ hg hg' P hP m ν z
  let s := (effectiveDiffusivity P hP m ν : ℝ)
  let X (i : Samples d) := localWeight hP ν m R C (location z m i.1) i.2
  let Y (i : Samples d) := localDefect ν m s (location z m i.1) i.2
  have h₁ := hg'.trans (min_le_left g₁ g₂)
  have h₂ := hg'.trans (min_le_right g₁ g₂)
  have hβ := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) hR).trans hcap
  have hm (i : Samples d) : Moment P 128 a (X i) := by
    let y := location z m i.1
    have hmeas := (measurable_holderTileDepthFactor hP ν hR (by linarith) m y).mono
      (Shell.restrictionSigma_le_ambient _ _) le_rfl
    have hZ := ((hk γ hg h₂ P hP m ν y 256 (by norm_num) i.2).2.2 2).1
    exact weight_moment hR hC.le (by positivity) (by positivity)
      (moment_depth hmeas hT.le (ht hP h₁ m y ν).2) hZ
  have hn (i : Samples d) (p : ℝ) (hp : 1 ≤ p) : Moment P p (b*p^2*Real.sqrt γ) (Y i) := by
    have h := (hk γ hg h₂ P hP m ν (location z m i.1) p hp i.2).2.2
    unfold b
    rw [add_mul, add_mul]
    exact moment_add hp (by positivity) (by positivity)
      (moment_abs (h 1).2) (moment_abs (h 3).2)
  obtain ⟨U,V,hu,hv,hl,hmu,hmv,he⟩ := common_bounds ha hb
    (X := X) (Y := Y) (fun _ _ => weight_nonneg hR hC.le ENNReal.toReal_nonneg)
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hm hn
  refine ⟨U,V,hu,hv,hl,hmu,hmv,?_⟩
  have hreg := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2
    (Model.omegaReg_measure_eq_one P hP)
  have hfin : ∀ᵐ ω ∂P.toMeasure, ∀ i : Locations d, finiteDepths hP ν m R (location z m i) ω :=
    ae_all_iff.mpr fun i => (ht hP h₁ m (location z m i) ν).1
  filter_upwards [hreg,hfin,he] with ω hω hf he'
  exact ⟨hω, fun i adj => ⟨hf i, he' (i,adj)⟩⟩

end SpontaneousStochasticity.BlockExpansion.LocalEstimates
