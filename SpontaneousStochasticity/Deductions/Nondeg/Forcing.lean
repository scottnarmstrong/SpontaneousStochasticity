module

public import SpontaneousStochasticity.Deductions.Nondeg.Noise
public import SpontaneousStochasticity.Gaussian.Nondeg.J4.Projection
import SpontaneousStochasticity.Deductions.Nondeg.Orbits
import SpontaneousStochasticity.Deductions.Nondeg.Projection
import SpontaneousStochasticity.Gaussian.Stationarity.J1

/-! # The forcing and its spectral projection in ordered white-noise coordinates -/

public section

namespace SpontaneousStochasticity.Deductions.Nondeg

open Homogenization hiding VectorL2 ScalarL2
open MeasureTheory Filter Gaussian TranslationSpectral Riesz EuclideanProjection
open Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Probability.Stationary
open scoped ENNReal FourierTransform RealInnerProductSpace Topology

noncomputable section

variable {d : ℕ} {psi : Vec d → ℝ} (hpsi : IsShellProfile d psi) (gamma a : ℝ)

private theorem projected_mem (F : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (hF : F ∈ j4_vectorChaos hpsi gamma a) :
    letI := gaussianChaos_invariant hpsi gamma a
    stationaryPotentialProjection F ∈ j4_vectorChaos hpsi gamma a := by
  let := gaussianChaos_invariant hpsi gamma a
  let := regOrbits (shellLawJ1_gaussianShellLaw hpsi a gamma)
  apply (j4_mem_vectorChaos hpsi gamma a).mpr
  intro i
  rw [projection_formula, ← realCoord, map_sum]
  simp_rw [← complexCoord, ← realEntry_apply]
  apply Submodule.sum_mem
  intro j _
  exact realEntry_mem i j _ _ fun z =>
    koopman_firstChaos hpsi gamma a z ((j4_mem_vectorChaos hpsi gamma a).mp hF j)

private theorem noise_test (l k : Fin d) (p : Fin d × Fin d) (f : GaussianSpatialL2 d) :
    j4_noiseSlice p (chaosSpatialTest l k f) = (1 / Real.sqrt 2 : ℝ) •
      ((if p = (l, k) then f else 0) - (if p = (k, l) then f else 0)) := by
  let g (q : Fin d × Fin d) : GaussianSpatialL2 d := if p = q then f else 0
  have he (q : Fin d × Fin d) : g q =ᵐ[volume] fun x => if p = q then f x else 0 := by
    by_cases h : p = q
    · simp [g, h]
    · simpa only [g, h, ite_false, Pi.zero_def] using Lp.coeFn_zero ℝ 2 (volume : Measure (Vec d))
  apply Lp.ext
  filter_upwards [j4_ae_noiseSlice p (chaosSpatialTest l k f),
    j4_ae_at_noiseEntry p (ae_chaosSpatialTest l k f), he (l,k), he (k,l),
    Lp.coeFn_smul (1 / Real.sqrt 2) (g (l,k) - g (k,l)), Lp.coeFn_sub (g (l,k)) (g (k,l))]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  refine (h₁.trans h₂).trans (Eq.trans ?_ h₅.symm)
  rw [Pi.smul_apply, h₆, Pi.sub_apply, h₃, h₄]
  rfl

variable (e : Vec d) (hm : MemLp (originForcing e) 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)

private theorem coordinate_forcing (i : Fin d) :
    vectorL2Coord i (zeroShellForcingL2 (gaussianShellLaw d gamma a psi) e hm) =
      ∑ k, e k • gaussianChaosPoint hpsi gamma a 0 i k := by
  let X := gaussianChaosPoint hpsi gamma a 0 i
  apply Lp.ext
  filter_upwards [j4_ae_vectorCoord i (zeroShellForcingL2 _ e hm),
    coeFn_zeroShellForcingL2 _ e hm, Lp.coeFn_finsetSum (s := Finset.univ) (fun k => e k • X k),
    ae_all_iff.2 (fun k => Lp.coeFn_smul (e k) (X k)),
    ae_all_iff.2 (fun k => ae_gaussianChaosPoint hpsi gamma a 0 i k)] with b hb hF hsum hs hp
  refine hb.trans ((congrArg (fun w : HilbertVec d => w i) hF).trans (Eq.trans ?_ hsum.symm))
  rw [Finset.sum_apply]
  change ∑ k, b 0 i k * e k = _
  apply Finset.sum_congr rfl
  intro k _
  rw [hs k, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact congrArg (e k * ·) (hp k).symm

private theorem forcing_slice (l k : Fin d) :
    j4_vectorTransform hpsi gamma a (zeroShellForcingL2 (gaussianShellLaw d gamma a psi) e hm) (l,k) =
      reflectedProfileVector hpsi (j4_forcingCoefficient a e (l,k)) := by
  apply j4_vector_ext
  intro i
  let f := profileTranslateLp hpsi 0
  have hpt (j : Fin d) :
      j4_scalarTransform hpsi gamma a (gaussianChaosPoint hpsi gamma a 0 i j) =
        a • chaosSpatialTest i j f :=
    (j4_scalarTransform_of_mem hpsi gamma a (gaussianChaosPoint_mem_firstChaos hpsi gamma a 0 i j)).trans
      (chaosIsometry_point hpsi gamma a 0 i j)
  have he (j : Fin d) : j4_noiseSlice (l,k)
      (j4_scalarTransform hpsi gamma a (e j • gaussianChaosPoint hpsi gamma a 0 i j)) =
      (a / Real.sqrt 2) • (((if k = j then if i = l then e j else 0 else 0) -
        (if l = j then if i = k then e j else 0 else 0)) • f) := by
    rw [map_smul, hpt, map_smul, map_smul, noise_test]
    have eq (m n : Fin d) : e j • (if (l,k) = (m,n) then f else 0) =
        (if k = n then if l = m then e j else 0 else 0) • f := by
      by_cases h : k = n <;> by_cases h' : l = m <;> simp [h, h']
    rw [smul_smul a, smul_comm, smul_sub, eq i j, eq j i, ← sub_smul]
    rw [show a * (1 / Real.sqrt 2) = a / Real.sqrt 2 by ring]
    congr 2
    by_cases h : i = k
    · simp [h, eq_comm]
    · simp [h, Ne.symm h, eq_comm]
  have hc : vectorL2Coord i (reflectedProfileVector hpsi (j4_forcingCoefficient a e (l,k))) =
      j4_forcingCoefficient a e (l,k) i • f := by
    apply Lp.ext
    filter_upwards [j4_ae_vectorCoord i (reflectedProfileVector hpsi (j4_forcingCoefficient a e (l,k))),
      ae_reflectedProfileVector hpsi (j4_forcingCoefficient a e (l,k)),
      Lp.coeFn_smul (j4_forcingCoefficient a e (l,k) i) f, profileTranslateLp_coeFn hpsi 0]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, PiLp.smul_apply, Pi.smul_apply]
    change _ = _ • profileTranslateLp hpsi 0 x
    rw [h₄, zero_sub, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [j4_coord_vectorTransform, coordinate_forcing hpsi gamma a e hm, hc, map_sum, map_sum]
  simp_rw [he, ← Finset.smul_sum, ← Finset.sum_smul]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_smul]
  rfl

/-- The projected shell forcing is a first-chaos vector, with one spatial
Fourier projection per ordered noise entry. -/
theorem forcing_projection (hd : 2 ≤ d) (hs : ∀ z : Vec d, Measure.map (translateReg z)
      (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure = (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    let q := zeroShellProjectedForcing (gaussianShellLaw d gamma a psi) hs e hm
    q ∈ j4_vectorChaos hpsi gamma a ∧
      ∀ p, j4_vectorTransform hpsi gamma a q p =
        euclideanGradientProjection d (reflectedProfileVector hpsi (j4_forcingCoefficient a e p)) := by
  let := gaussianChaos_invariant hpsi gamma a
  let F := zeroShellForcingL2 (gaussianShellLaw d gamma a psi) e hm
  have hF : F ∈ j4_vectorChaos hpsi gamma a := by
    apply (j4_mem_vectorChaos hpsi gamma a).mpr
    intro i
    unfold F
    rw [coordinate_forcing hpsi gamma a e hm]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (gaussianChaosPoint_mem_firstChaos hpsi gamma a 0 i k)
  refine ⟨projected_mem hpsi gamma a F hF, ?_⟩
  rintro ⟨l,k⟩
  rw [← forcing_slice hpsi gamma a e hm]
  exact noise_projection hpsi gamma a hd F hF (l,k)

end

end SpontaneousStochasticity.Deductions.Nondeg
