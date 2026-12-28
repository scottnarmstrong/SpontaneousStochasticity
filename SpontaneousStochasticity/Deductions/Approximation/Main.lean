module

public import SpontaneousStochasticity.Deductions.Approximation.Streams
public import SpontaneousStochasticity.Deductions.Approximation.Modulus
public import SpontaneousStochasticity.Deductions.Approximation.Tight
import all SpontaneousStochasticity.PathResults.UnitSource.Main
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier

/-! # Closed cube potentials and selection data for Proposition 7.8 -/

public section

namespace SpontaneousStochasticity.Deductions.Approximation

open Filter Homogenization MarkovProcess MeasureTheory PathResults Set Yaglom
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}
open DivergenceFormProcess.Form Pairing Resolvent ZeroTraceSobolev UniformRates TopologicalSpace
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped Matrix.Norms.Elementwise Distributions RealInnerProductSpace

variable {γ : ℝ} {ν : Ioi (0 : ℝ)} {a : ℕ → Ioi (0 : ℝ)} {V : ℕ → Family d}
  {H : ℕ → SmoothStream d}

private theorem rep_exists (hh : cubeHolderStmt) (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {k : CoeffField d} (hk : Continuous k) (hs : ∀ x, matTranspose (k x) = -k x)
    (ν : Ioi (0 : ℝ)) {b : ℝ} (hb : 0 < b) {f : Vec d → ℝ}
    {F : ScalarL2 (openCube z r)} (hF : ⇑F =ᵐ[volume.restrict (openCube z r)] f)
    (hbounded : MemLp F ∞ (volume.restrict (openCube z r))) :
    ∃ v, represents (openCube z r) ν b k f v := by
  let : NeZero d := ⟨by omega⟩
  have hm := cube_memLp hk z hr
  have hsk := Eventually.of_forall (f := ae (volume.restrict (openCube z r))) hs
  obtain ⟨v, hz, he, -⟩ := (hh d hd).2 z r hr k hm hsk b hb.le F hbounded
  exact ⟨_, UnitSource.weak_representative (killed_openCube_domain z r)
    ν.property hb.le hm hsk hF (v ν) (hz ν) (he ν)⟩

private theorem fixed_cube (hc : comparisonStmt) (hh : cubeHolderStmt) (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ)/32) (j : OmegaReg d γ)
    (hH : Controlled H (anchoredStream hg j)) (ha : Tendsto a atTop (𝓝 ν))
    (hV : ∀ n, SmoothOccupations (H n) (a n) (V n))
    (z : Vec d) {r : ℝ} (hr : 0 < r) {b : ℝ} (hb : 0 < b)
    (f : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ v, represents (openCube z r) ν b (anchoredStream hg j) f v ∧
      (∀ n, ContinuousOn (fun x => ∫ w, Viscous.occupationIntegral (openCube z r) b f w
        ∂(V n x).toMeasure) (closure (openCube z r))) ∧
      TendstoUniformlyOn (fun n x => ∫ w, Viscous.occupationIntegral (openCube z r) b f w
        ∂(V n x).toMeasure) v atTop (closure (openCube z r)) := by
  let : NeZero d := ⟨by omega⟩
  let Q := openCube z r
  let μ := volume.restrict Q
  have hQ := killed_openCube_domain z r
  have : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨D, hD⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let M := 1 + |D|
  have hM : 0 < M := by unfold M; positivity
  have hbound (x) : ‖f x‖ ≤ M := (hD x).trans (by unfold M; linarith [le_abs_self D])
  have hf : MemLp f ∞ μ := memLp_top_of_bound f.continuous.aestronglyMeasurable M
    (Eventually.of_forall hbound)
  have hf' := hf.mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
  let F : ScalarL2 Q := hf'.toLp f
  have hF : ⇑F =ᵐ[μ] f := hf'.coeFn_toLp
  have hk := killed_anchoredStream_continuous hg j
  have hs := killed_anchoredStream_skew hg j
  obtain ⟨v, hv⟩ := rep_exists hh hd z hr hk hs ν hb hF (hf.ae_eq hF.symm)
  obtain ⟨u, -, hu, hu'⟩ := weak_load hF hv
  choose v' hv' he using fun n => hV n z r hr b hb f
  choose w hw hw' hw'' using fun n => weak_load hF (hv' n)
  have hl := compare_cube hc hd z hr hH hk hs ha hb F u hu' w hw''
  obtain ⟨m, _, hm, hmin⟩ := viscosity_bounds ha
  have hload : ∀ᵐ x ∂μ, |F x| ≤ M := by
    filter_upwards [hF] with x hx
    rw [hx, ← Real.norm_eq_abs]
    exact hbound x
  obtain ⟨α, C, ha', hC, hmod⟩ := cube_modulus hd hh z hr hH hm (fun n => (hmin n).1)
    hb hM hload w hw (fun n => (hv' n).1) hw'
  have hlim := uniform_upgrade hQ hl hw' hu hv.1 ha' hC hmod
  refine ⟨v, hv, fun n => (hv' n).1.continuousOn.congr (fun _ hx => (he n _ hx).symm), ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with n hn
  intro x hx
  rw [← he n x hx]
  exact hn x hx

private theorem cube_data (hc : comparisonStmt) (hh : cubeHolderStmt) (hd : 2 ≤ d)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ)/32) (j : OmegaReg d γ)
    (hH : Controlled H (anchoredStream hg j)) (ha : Tendsto a atTop (𝓝 ν))
    (hV : ∀ n, SmoothOccupations (H n) (a n) (V n))
    (Q : Opens (Vec d)) (hQ : Q ∈ cubes d) (b : ℝ) (hb : 0 < b) (f : 𝓓(Q, ℝ)) :
    ∃ v, represents Q ν b (anchoredStream hg j) f v ∧
      (∀ n, ContinuousOn (occupation (V n) Q b f) (closure (Q : Set (Vec d)))) ∧
      TendstoUniformlyOn (fun n => occupation (V n) Q b f) v atTop (closure (Q : Set (Vec d))) := by
  obtain ⟨z,r,hr,he⟩ := hQ
  let g : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
  have h := fixed_cube hc hh hd hg j hH ha hV z hr hb g
  rw [← he] at h
  exact h

/-- Steps 2 and 3 of Proposition 7.8. The same smooth laws give
uniform convergence on every closed cube, tightness over compact starts,
and vanishing arrival probabilities at infinity. -/
theorem smoothSelectionData (hc : comparisonStmt) (hh : cubeHolderStmt)
    (he : containmentStmt) : smoothSelectionDataStmt := by
  classical
  intro d hd γ hg j H hH ν a ha V hV
  have h := uniform_exits he hd hH ha (fun n => (hV n).2)
  have hm := fun n => (hV n).1
  let P (Q : Opens (Vec d)) (b : ℝ) (f : 𝓓(Q, ℝ)) (v : Vec d → ℝ) :=
    represents Q ν b (anchoredStream hg j) f v ∧
    (∀ n, ContinuousOn (occupation (V n) Q b f) (closure (Q : Set (Vec d)))) ∧
    TendstoUniformlyOn (fun n => occupation (V n) Q b f) v atTop (closure (Q : Set (Vec d)))
  have hp (Q : Opens (Vec d)) (b : ℝ) (f : 𝓓(Q, ℝ)) :
      ∃ v, Q ∈ cubes d → 0 < b → P Q b f v := by
    by_cases hgood : Q ∈ cubes d ∧ 0 < b
    · obtain ⟨v,hv⟩ := cube_data hc hh hd hg j hH ha (fun n => (hV n).2) Q hgood.1 b hgood.2 f
      exact ⟨v, fun _ _ => hv⟩
    exact ⟨0, fun hQ hb => (hgood ⟨hQ,hb⟩).elim⟩
  choose U hU using hp
  have hcoll : cubeCollection (cubes d) :=
    ⟨fun _ hQ => hQ, fun M => ⟨0, (3 : ℝ)^(M : ℕ), by positivity, rfl⟩⟩
  exact ⟨h.far, U, ⟨hcoll, hm, h.tight hm, fun Q hQ b hb f => (hU Q b f hQ hb).2⟩,
    fun Q hQ b hb f => (hU Q b f hQ hb).1⟩

end SpontaneousStochasticity.Deductions.Approximation
