module

public import SpontaneousStochasticity.Deductions.Graph.Killed
public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Interfaces.Scalar
import SpontaneousStochasticity.Deductions.Graph.Unit
import SpontaneousStochasticity.Deductions.Graph.CubeBounds
import SpontaneousStochasticity.Deductions.Graph.Cutoff

/-! # Convergence and Sobolev bounds on the generator graph -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open Algsuperdiff.Frozen.Assumptions CurrentResults Cellprob Homogenization MeasureTheory Set TopologicalSpace Yaglom
open Interfaces.Domain Interfaces.Energyform Interfaces.Invariance Interfaces.Killedgraph Interfaces.Scalar
open scoped ENNReal

private theorem dyadic_endpoint (i : ℕ) :
    (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ (cellDyadicViscosity i).1 ∧
    (cellDyadicViscosity i).1 ≤ (2 : ℝ) ^ (-(i : ℤ)) := by
  have he : (cellDyadicViscosity i).1 = (2 : ℝ) ^ (-(i : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    rfl
  rw [he]
  exact ⟨zpow_le_zpow_right₀ (by norm_num) (by omega), le_rfl⟩

/-- Lemma 10.9, Steps 1 and 2. On one signed event the viscous unit solutions
approximate the generator graph, with uniform cutoff and cube bounds. -/
theorem graphBounds (hKilled : killedSemigroupStmt) (hI : dissInvarianceIiStmt)
    (hR : dissResolventStmt) (hD : dissipationStmt)
    (hgrad : localGradientStmt) (hsob : uniformSobolevStmt) : graphBoundsStmt := by
  intro d _ hd c hc
  obtain ⟨F, H, _, hH, hgradient⟩ := hgrad d hd
  obtain ⟨gG, hG⟩ := hgradient c hc
  obtain ⟨gK, hK⟩ := hKilled d hd c hc
  obtain ⟨gS, hS⟩ := hsob d hd c hc
  let g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32} :=
    ⟨min gG.1 (min gK.1 gS.1), lt_min gG.2.1 (lt_min gK.2.1 gS.2.1),
      (min_le_left ..).trans gG.2.2⟩
  refine ⟨g, ?_⟩
  intro γ hγ P hP hg A hA L hL
  have hm : γ ≤ gG.1 ∧ γ ≤ min gK.1 gS.1 := le_min_iff.mp hγ.2
  have hm' := le_min_iff.mp hm.2
  obtain ⟨E, hEm, hEp, _, hE⟩ := hG γ ⟨hγ.1, hm.1⟩ P hP
  obtain ⟨B, hBA, hBs, hBm, hBp, hB⟩ := hK γ ⟨hγ.1, hm'.1⟩ P hP A hA L hL
  obtain ⟨S, hSm, hSp, _, hSob⟩ := hS γ ⟨hγ.1, hm'.2⟩ P hP
  obtain ⟨hTs, hTm, hTp⟩ := signed_intersection hP hBs hBm hBp hEm hEp
  let T := B ∩ (E ∩ ShellField.negateSequence ⁻¹' E)
  obtain ⟨hUs, hUm, hUp⟩ := signed_intersection hP hTs hTm hTp hSm hSp
  refine ⟨T ∩ (S ∩ ShellField.negateSequence ⁻¹' S), fun _ hj => hBA hj.1.1,
    hUs, hUm, hUp, ?_⟩
  intro j hj
  let k : OmegaReg d γ := ⟨j.1, hA j.2⟩
  have hApprox (G : Opens (Vec d)) (hG : isScalarGeneratorDomainSet G)
      (u v : ScalarL2 (G : Set (Vec d))) (hu : HasPathGeneratorValue (L j) G u v) :
      UnitApproximation (anchoredStream hg k) G u v := by
    rcases hG with rfl | ⟨M, rfl⟩
    · exact whole_unit_approx hd hg hI hR hD P hA L hL j u v hu
    · obtain ⟨R, hR, _, hgraph, _⟩ := (hB j hj.1.1 M).2.2.1 ⟨1, one_pos⟩
      have hu' : isKilledGraphResolvent (L j) (triadicCube d M) 1 (u - v) u := by
        simpa only [isKilledGraphResolvent, one_smul, sub_sub_cancel] using hu
      exact cube_unit_approx hg k M u v R hR ((hgraph (u - v) u).mp hu')
  refine ⟨?_, ?_, hApprox⟩
  · exact cube_bounds hg k (L j) (fun M => hApprox _ (Or.inr ⟨M, rfl⟩))
      (fun M => hSob k hj.2.1 false M)
  · apply graph_cutoff hg k (L j) hApprox F H hH
    intro a δ ha ha' hδ
    obtain ⟨K, _, hK, hb⟩ := hE k hj.1.2.1 a δ ha ha' hδ
    refine ⟨K, hK, fun i M => ?_⟩
    obtain ⟨hlo, hhi⟩ := dyadic_endpoint i
    exact hb i (cellDyadicViscosity i) hlo hhi false M

end SpontaneousStochasticity.Deductions.Graph
