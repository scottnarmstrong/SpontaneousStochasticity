module

public import SpontaneousStochasticity.Deductions.Commutator.Main
public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Endpoint.MollifierDerivative
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SpontaneousStochasticity.Endpoint.DyadicPieces
public import SpontaneousStochasticity.Endpoint.ModulusHolder
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import SpontaneousStochasticity.Modulus.StreamBounds
public import SpontaneousStochasticity.Deductions.Results.Stream
import SpontaneousStochasticity.Deductions.Pairing.Multiplier
import SpontaneousStochasticity.Deductions.FellerEndpoint.Constancy
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Approximation
import SpontaneousStochasticity.Deductions.FellerEndpoint.Generator
public import SpontaneousStochasticity.Deductions.FellerEndpoint.Restart
import SpontaneousStochasticity.Deductions.FellerEndpoint.PathLimits
import SpontaneousStochasticity.Deductions.Current.Events
public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.CurrentResults.Factors.Main
import SpontaneousStochasticity.CurrentResults.Gradient.Main
import SpontaneousStochasticity.CurrentResults.Defects.Dyadic

/-! # The whole-space Feller generator at the critical Sobolev endpoint -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open Algsuperdiff.Frozen.Assumptions CurrentResults Filter Homogenization MeasureTheory
open MarkovProcess TopologicalSpace Set Yaglom Cellprob
open Deductions.Pairing
open scoped BoundedContinuousFunction NNReal ENNReal Topology ZeroAtInfty

variable {d : ℕ} {γ : ℝ}

/-- The fixed dyadic subsequence in the dissipation lemma supplies the uniform
cell estimates independently of the bounded source. -/
theorem budget_gradient [NeZero d] (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (s : OmegaReg d γ) {I : ℕ → ℕ}
    (hI : (⨆ n, dyadicBudget hg s (5 * γ / 4) 1 (I n)) < ⊤) :
    ∃ (T : ℕ+ → ℝ) (A : ℝ) (K : ℕ+ → ℕ → ℝ) (B : ℝ → ℝ),
      0 ≤ A ∧ (∀ r, 0 ≤ B r) ∧ (∀ M i, 1 ≤ K M i ∧ K M i ≤ T M) ∧
      ∀ M i, GradientBounds hg s (cellDyadicViscosity (I i)) M (K M i) (5 * γ / 4) A B := by
  let a := 5 * γ / 4
  have ha : 0 < a := by dsimp [a]; linarith [hg.1]
  have ha' : a ≤ 1 / 2 := by dsimp [a]; linarith [hg.2]
  obtain ⟨A, B, hA, hB, hgrad⟩ := gradientBounds d hd a ha ha'
  let K (M : ℕ+) (i : ℕ) := (3 : ℝ) ^ ((1 : ℝ) * M.val) *
    (dyadicBudget hg s a 1 (I i)).toReal
  let T (M : ℕ+) := (3 : ℝ) ^ ((1 : ℝ) * M.val) *
    (⨆ n, dyadicBudget hg s a 1 (I n)).toReal
  have hfin (i : ℕ) : dyadicBudget hg s a 1 (I i) < ⊤ :=
    (le_iSup (fun n => dyadicBudget hg s a 1 (I n)) i).trans_lt hI
  have hK (M : ℕ+) (i : ℕ) : 1 ≤ K M i := by
    have hh : (1 : ℝ≥0∞) ≤ dyadicBudget hg s a 1 (I i) :=
      (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans le_self_add
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (hfin i).ne hh)
  refine ⟨T, A, K, B, hA, hB, ?_, ?_⟩
  · intro M i
    exact ⟨hK M i, mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hI.ne (le_iSup (fun n => dyadicBudget hg s a 1 (I n)) i)) (by positivity)⟩
  · intro M i
    obtain ⟨hlo, hhi⟩ := CurrentResults.Defects.dyadic_interval (I i)
    exact hgrad γ hg s (cellDyadicViscosity (I i)) M (K M i) (hK M i)
      (Factors.cell_control hg s a 1 (I i) (hfin i) (cellDyadicViscosity (I i)) hlo hhi false M)

/-- After Theorem 1.8. Both logarithmic and ordinary critical Sobolev
regularity force a whole-space Feller generator function to be locally
constant, with zero generator on every such open set. The global constant
vanishes at infinity. -/
theorem fellerEndpoint (hlocal : localDissipationStmt)
    (h10 : type_of% (@Commutator.exists_endpoint_commutator_sum))
    (hseries : type_of% (@Deductions.Results.anchoredStream_tendstoLocallyUniformly))
    (hmod : type_of% (@Modulus.anchoredStream_quantitative_bounds))
    (htests : cellTestsStmt) (hmono : type_of% (@Resolvent.killedWeak_domain_mono))
    (hcc : Interfaces.Closed.closedCubeEventExistsStmt)
    (hzero : Interfaces.Gridselect.zeroKilledResolventExistsUniqueStmt)
    (hid : Interfaces.Occupation.killedIdentificationStmt)
    (hlaws : PathResults.viscousLawsStmt) : fellerEndpointStmt := by
  have hstream : StreamBounds := ⟨hseries, hmod⟩
  unfold fellerEndpointStmt OnSignedPaths
  intro d _ hd c hc
  obtain ⟨g, hev⟩ := hlocal d hd c hc
  obtain ⟨g', hg', hcap, hclosed⟩ := hcc d c hd hc
  refine ⟨⟨min g.1 g', lt_min g.2.1 hg', (min_le_left _ _).trans g.2.2⟩, ?_⟩
  intro γ h P hP hg A hA L hL
  obtain ⟨Acc, hAcc⟩ := hclosed γ h.1 (h.2.trans (min_le_right ..)) P hP
  have hvis (s : OmegaReg d γ) (ν : Set.Ioi (0 : ℝ)) := ((hlaws.2 d hd γ hg ν).2 s).1
  obtain ⟨E, hEA, hsign, hm, hp, he⟩ := hev γ ⟨h.1, h.2.trans (min_le_left ..)⟩ P hP A hA L hL
  obtain ⟨Event, hBsub, hsignB, hmB, hpB⟩ := Current.signed_core hP hsign hm hp hAcc.1 hAcc.2.1
  refine ⟨Event, fun _ hj => hEA (hBsub hj).1, hsignB, hmB, hpB, ?_⟩
  intro j hj
  have hj' := (hBsub ((hsignB j.1).2 hj)).2
  let s : OmegaReg d γ := ⟨j.1, hA j.2⟩
  obtain ⟨⟨I, hI, hfin⟩, _⟩ := (he j (hBsub hj).1).2.2
  let ν := fun n => cellDyadicViscosity (I n)
  have hν := (tendsto_comap_iff.mp (CurrentResults.Defects.dyadic_tendsto hI)).mono_right nhdsWithin_le_nhds
  obtain ⟨T, A₀, K, B, hA₀, hB, hK, hb⟩ := budget_gradient hd hg s hfin
  have hcont := limit_continuous hd hg hL j hlaws
  have hstart := (selected_starts hd hg hL hvis).2 j
  have hsem (t r : ℝ≥0) (f : Vec d →ᵇ ℝ) (x : Vec d) :
      (∫ w, f (w (t+r)) ∂(L j x).toMeasure) =
        ∫ w, (∫ z, f (z r) ∂(L j (w t)).toMeasure) ∂(L j x).toMeasure := by
    have H := limit_restart hd hg hL j hlaws t x 1
      (f.compContinuous ⟨ContinuousPath.eval r, ContinuousPath.continuous_eval r⟩) measurable_const
    simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply, one_mul, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk, ContinuousPath.eval_apply, ContinuousPath.shift_apply] using H
  intro u v huv
  have hu := generator_unit_resolvent (L j) hcont hstart hsem u v huv
  have hdata (M : ℕ+) := local_approximation hd hg hL j (ν := ν) hν M (u-v).toBCF u.toBCF hu
    (T M) A₀ (K M) B hB (hK M) (hb M) hAcc hj' hzero hid hmono hvis
  exact endpoint_of_local_approximations hd htests hstream h10 hg s
    hν u v T A₀ hA₀ K B hK hb hdata

end SpontaneousStochasticity.Deductions.FellerEndpoint
