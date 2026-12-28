module

public import SpontaneousStochasticity.Deductions.Chain.Prefix
public import SpontaneousStochasticity.Interfaces.Chain
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Chain.Time
import SpontaneousStochasticity.Deductions.Chain.Viscous
import SpontaneousStochasticity.Deductions.Chain.Averaging
import SpontaneousStochasticity.Chain.Limit

/-! # The annealed directional lower tail at a fixed time -/

@[expose] public section

namespace SpontaneousStochasticity.Deductions.Chain

open Homogenization MarkovProcess MeasureTheory Set Filter Viscous PathResults Localexit
open CoarseObservables Gauss SpontaneousStochasticity.Chain
open scoped NNReal ENNReal Topology

noncomputable section

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem center_succ (e : Vec d) (i : ℕ) :
    chainCenter e i + (1/8 : ℝ) • e = chainCenter e (i+1) := by
  rw [chainCenter, chainCenter, ← add_smul, Nat.cast_succ]
  congr 1
  ring

/-- The quenched crossing probability at the final prescribed time. -/
theorem finite_crossing (L : Family d) (hL : markovFamily L) (D : ℝ) (hD : 0 < D)
    (T : ℝ≥0) (hT : 1 ≤ D*T) (e : Vec d) (he : euclideanNorm e = 1) (p : ℝ)
    (hstep : ∀ i < ⌊D*(T : ℝ)⌋₊, ∀ x : Vec d, euclideanDist x (chainCenter e i) ≤ 1/32 →
      ∀ s ∈ Icc (1 : ℝ) 2,
        ENNReal.ofReal p ≤ (L x).toMeasure
          {w | euclideanDist (w (s/D).toNNReal) (chainCenter e i + (1/8 : ℝ) • e) ≤ 1/32 ∧
            ((s/D).toNNReal : ℝ≥0∞) < ContinuousPath.exitTime (openCube (chainCenter e i) 1) w}) :
    ENNReal.ofReal p ^ ⌊D*(T : ℝ)⌋₊ ≤
      (L 0).toMeasure {w | (3/64 : ℝ)*D*T ≤ vecDot e (w T)} := by
  let N := ⌊D*(T : ℝ)⌋₊
  let s := D*T/N
  let h := (s/D).toNNReal
  obtain ⟨hN, _, hN₂, hs, htime⟩ := step_size D hD T hT
  refine (occupancy_probability L hL e h (ENNReal.ofReal p) N ?_).trans
    (measure_mono (endpoint e he D T N h hN hN₂ htime))
  intro i hi x hx
  refine (hstep i hi x hx s hs).trans (measure_mono ?_)
  intro w hw
  exact (show euclideanDist (w h) (chainCenter e (i+1)) ≤ 1/32 from by
    rw [← center_succ]
    exact hw.1)

/-- Proposition 2.11. The directional annealed lower tail follows from the
one-step estimate and the uniform prefix recurrence, then weak convergence
on the supplied full-measure family. -/
theorem tailsIv (hs : prescribedStepStmt) (hv : viscousLawsStmt) : Interfaces.Chain.tailsIvStmt := by
  intro d hd cstar hcstar
  obtain ⟨p, hp, hpres⟩ := hs d hd
  obtain ⟨g₀, reg, inj, ε, c, C, hreg, hinj, hε, hc, hC, hstep⟩ := hpres cstar hcstar
  obtain ⟨g₁, hprefix⟩ := «prefix» d hd cstar hcstar reg inj ε c hreg hinj hε hc
  let g : Ioc (0 : ℝ) (1/32) := ⟨min g₀.1 g₁.1, lt_min g₀.2.1 g₁.2.1,
    (min_le_left _ _).trans g₀.2.2⟩
  refine ⟨g, 1 - Real.log p, 1, 3/64, by linarith only [Real.log_neg hp.1 hp.2],
    by norm_num, by norm_num, ?_⟩
  intro γ hγ P hP hg V hV A hAr L hL hMeas D avg e he T hT
  have hD : 0 < D := Real.sqrt_pos.mpr (div_pos hcstar hγ.1)
  have hγ₀ : 0 < γ ∧ γ ≤ g₀.1 := ⟨hγ.1, hγ.2.trans (min_le_left _ _)⟩
  have hγ₁ : 0 < γ ∧ γ ≤ g₁.1 := ⟨hγ.1, hγ.2.trans (min_le_right _ _)⟩
  let Lν (n : ℕ) (j : A) := V ⟨j.1, hAr j.2⟩ (chainViscosity n)
  have hEq (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) : V j ν = livePathLawFor hd hg j ν :=
    identify hd hg j ν hv (hV j ν)
  have hν (n : ℕ) : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry (Lν n)) := by
    let r : A → OmegaReg d γ := fun j => ⟨j.1, hAr j.2⟩
    have hr : Measurable r := measurable_subtype_coe.subtype_mk
    have hm := (hv.2 d hd γ hg (chainViscosity n)).1
    have heq : Lν n = fun j => livePathLawFor hd hg (r j) (chainViscosity n) := by
      funext j
      exact hEq _ _
    rw [heq]
    exact hm.comp ((hr.comp measurable_fst).prodMk measurable_snd)
  let avgν (n : ℕ) := annealedPathLaw P hL.2.1 hL.2.2.1 (Lν n) (hν n)
  have ht : ∀ᵐ j : A ∂(P.toMeasure.comap ((↑) : A → ShellSequence d)),
      Tendsto (fun n => Lν n j 0) atTop (𝓝 (L j 0)) :=
    ae_of_all _ fun j => chain_quenched_tendsto hL j 0
  have hlim : Tendsto avgν atTop (𝓝 avg) :=
    chain_annealed_tendsto P hL.2.1 hL.2.2.1 Lν L hν hMeas ht
  let S : Set (ContinuousPath (Vec d)) := {w | (3/64 : ℝ)*D*T ≤ vecDot e (w T)}
  have hS : IsClosed S := directional_closed e T _
  have hpositive : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-(1 - Real.log p) * D*T)) ≤
      (avgν n).toMeasure S := by
    filter_upwards [tendsto_chainViscosity.eventually_lt_const hD] with n hn
    let ν := chainViscosity n
    let N := ⌊D*(T : ℝ)⌋₊
    let E := ⋂ i < N, localexitComparisonEvent hP ν reg inj (chainCenter e i) ε
    have hE : MeasurableSet E := MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ : i < N =>
      measurableSet_localexitComparisonEvent hP ν reg inj _ ε
    have hmass := hprefix γ hγ₁ P hP ν
      (fun y => (hstep γ hγ₀ P hP ν hn.le y).1) e he N
    have hquench (j : A) (hj : j.1 ∈ E) : ENNReal.ofReal p ^ N ≤ (Lν n j 0).toMeasure S := by
      refine finite_crossing _ (markov_of_viscous hg ⟨j.1, hAr j.2⟩ ν (hV _ _)) D hD T hT e he p ?_
      intro i hi x hx s hss
      have hgood := (mem_iInter.mp (mem_iInter.mp hj i)) hi
      let jreg : OmegaReg d γ := ⟨j.1, hAr j.2⟩
      have hcross := (hstep γ hγ₀ P hP ν hn.le (chainCenter e i)).2.2 e he jreg hgood x hx s hss
      exact hcross.trans_eq (congrArg (fun F : Family d => (F x).toMeasure _)
        (hEq jreg ν)).symm
    have hcost := crossing_cost p hp (D*T) N (Nat.floor_le (by positivity))
    rw [← mul_assoc] at hcost
    exact hcost.trans ((mul_le_mul' hmass le_rfl).trans
      (average_lower P hL.2.1 hL.2.2.1 (hν n) hE hS.measurableSet _ hquench))
  exact (le_limsup_of_frequently_le hpositive.frequently).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hS)

end
end SpontaneousStochasticity.Deductions.Chain
