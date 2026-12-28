module

public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Statements.Defs.AnchoredStream
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Homogenization.Sobolev.H1.Definitions
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import SpontaneousStochasticity.Deductions.Results.Stream
import Algsuperdiff.Section3.Cutoff.CoefficientFamily
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift

/-! # The finite cutoffs in the anchored stream gauge -/

public section

namespace SpontaneousStochasticity.Gauge

open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Provider.ExcessDecay
open Homogenization Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma : ℝ}

private theorem cutoff_zero_eq_nonpositive_tsum (omega : CutoffSample d) (x : Vec d) :
    cutoff 0 omega x = ∑' m : ℕ, omega.1 (-(m : ℤ)) x := by
  obtain ⟨ell, hell⟩ := exists_nat_openOriginCube_of_isCompact (isCompact_singleton (x := x))
  have hx : x ∈ openCubeSet (originCube d (ell : ℤ)) := hell (Set.mem_singleton x)
  have hs (i k : Fin d) : Summable (fun m : ℕ => omega.1 (-(m : ℤ)) x i k) := by
    refine (lowerTailGood_summable omega.2 ell 0).of_norm_bounded fun m => ?_
    simpa only [Real.norm_eq_abs, zero_sub] using
      abs_entry_le_localCubeControl ell (omega.1 (-(m : ℤ))) hx i k
  have hs' (i : Fin d) : Summable (fun m : ℕ => omega.1 (-(m : ℤ)) x i) :=
    Pi.summable.mpr (hs i)
  ext i k
  simp only [cutoff_apply_entry, zero_sub]
  have hrow : (∑' m : ℕ, omega.1 (-(m : ℤ)) x) i =
      ∑' m : ℕ, omega.1 (-(m : ℤ)) x i :=
    Pi.tsum_apply (Pi.summable.mpr hs')
  exact (Pi.tsum_apply (hs' i)).symm.trans (congrFun hrow k).symm

/-- The nonpositive shells set the value of the anchored stream at the origin. -/
theorem anchoredStream_zero_eq_cutoff_zero (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) :
    anchoredStream hgamma j 0 = cutoff 0 (cutoffSampleOfOmegaReg hgamma.1 j) 0 := by
  rw [cutoff_zero_eq_nonpositive_tsum, anchoredStream]
  simp only [sub_self, tsum_zero, add_zero]
  rfl

private theorem finiteShellIncrement_nat (j : ShellSequence d) (L : ℕ) (x : Vec d) :
    finiteShellIncrement j 0 (L : ℤ) x =
      ∑ n ∈ Finset.range L, j ((n : ℤ) + 1) x := by
  rw [finiteShellIncrement_apply]
  refine Finset.sum_nbij' (fun n : ℤ => (n - 1).toNat) (fun n : ℕ => (n : ℤ) + 1)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    rw [Finset.mem_range]
    omega
  · intro n hn
    simp only [Finset.mem_range] at hn
    rw [Finset.mem_Ioc]
    omega
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    omega
  · intro n _
    omega
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    rw [show (((n - 1).toNat : ℕ) : ℤ) + 1 = n by omega]
    rfl

/-- Subtract exactly the positive shell values at the origin through the upper cutoff. -/
theorem recenteredCutoff_tendstoLocallyUniformly (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) :
    TendstoLocallyUniformly
      (fun L : ℤ => fun x : Vec d =>
        cutoff L (cutoffSampleOfOmegaReg hgamma.1 j) x - finiteShellIncrement j.1 0 L 0)
      (anchoredStream hgamma j) atTop := by
  let omega := cutoffSampleOfOmegaReg hgamma.1 j
  have hconst : TendstoLocallyUniformly (fun _ : ℕ => fun x => cutoff 0 omega x)
      (fun x => cutoff 0 omega x) atTop := by
    intro u hu x
    exact ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  have h := hconst.add (Deductions.Results.anchoredStream_tendstoLocallyUniformly hgamma j).2
  have hnat : TendstoLocallyUniformly
      (fun L : ℕ => fun x : Vec d =>
        cutoff (L : ℤ) omega x - finiteShellIncrement j.1 0 (L : ℤ) 0)
      (anchoredStream hgamma j) atTop := by
    refine (h.congr ?_).congr_right ?_
    · intro L x
      have hcut := congrArg (fun a : RegCoeffField d => a x)
        (cutoff_add_finiteShellIncrement omega (n := 0) (m := (L : ℤ)) (Int.natCast_nonneg L))
      change cutoff 0 omega x + finiteShellIncrement j.1 0 (L : ℤ) x = cutoff (L : ℤ) omega x
        at hcut
      change cutoff 0 omega x + (∑ n ∈ Finset.range L, (j.1 ((n : ℤ) + 1) x -
          j.1 ((n : ℤ) + 1) 0)) = _
      rw [← hcut, Finset.sum_sub_distrib, finiteShellIncrement_nat, finiteShellIncrement_nat]
      abel
    · intro x
      change cutoff 0 omega x + _ = anchoredStream hgamma j x
      rw [cutoff_zero_eq_nonpositive_tsum]
      rfl
  rw [← Nat.map_cast_int_atTop]
  intro u hu x
  obtain ⟨s, hs, hsu⟩ := hnat u hu x
  exact ⟨s, hs, eventually_map.mpr hsu⟩

/-- The locally uniform convergence is uniform on every bounded set. -/
theorem recenteredCutoff_tendstoUniformlyOn_bounded
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    {S : Set (Vec d)} (hS : Bornology.IsBounded S) :
    TendstoUniformlyOn
      (fun L : ℤ => fun x : Vec d =>
        cutoff L (cutoffSampleOfOmegaReg hgamma.1 j) x - finiteShellIncrement j.1 0 L 0)
      (anchoredStream hgamma j) atTop S :=
  ((tendstoLocallyUniformly_iff_forall_isCompact.mp
    (recenteredCutoff_tendstoLocallyUniformly hgamma j)) _ hS.isCompact_closure).mono
      subset_closure

/-- The recentered coefficient has the same weak pairing on the open cube. -/
theorem integral_recenteredCutoff_eq (hgamma : 0 < gamma) (j : OmegaReg d gamma)
    (nu : ℝ) (L : ℤ) (z : Vec d) (r : ℝ)
    (u : H1Function (openCube z r)) (phi : H10Function (openCube z r)) :
    ∫ x in openCube z r,
        vecDot (matVecMul (coefficientCutoff nu L (cutoffSampleOfOmegaReg hgamma j) x -
          finiteShellIncrement j.1 0 L 0) (u.grad x)) (phi.toH1Function.grad x) ∂volume =
      ∫ x in openCube z r,
        vecDot (matVecMul (coefficientCutoff nu L (cutoffSampleOfOmegaReg hgamma j) x)
          (u.grad x)) (phi.toH1Function.grad x) ∂volume :=
  integral_vecDot_matVecMul_sub_const_eq_of_skew
    (fun x => coefficientCutoff nu L (cutoffSampleOfOmegaReg hgamma j) x)
    (finiteShellIncrement_skew j.1 0 L 0) u phi

end SpontaneousStochasticity.Gauge
