module

public import SpontaneousStochasticity.Interfaces.Energyform
public import MarkovProcess.Semigroup.Generator
import MarkovProcess.Semigroup.Resolvent
import Mathlib.MeasureTheory.Function.L2Space

/-! # The whole-space viscous generator and differentiation of its orbits -/

public section

namespace SpontaneousStochasticity.Scalar

open Homogenization MarkovProcess.Semigroup MeasureTheory TopologicalSpace
open Interfaces.Energyform Interfaces.Invariance
open scoped Distributions NNReal InnerProductSpace

/-- The orbits of generator-domain data are differentiable for positive time and
continuous in the graph norm up to time zero. -/
theorem scalar_generator_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : StronglyContinuousContractionSemigroup E) (v : S.generatorDomain) :
    Continuous (fun t : ℝ≥0 => S t (v : E)) ∧
    Continuous (fun t : ℝ≥0 => S.generator ⟨S t (v : E), S.operator_mem_generatorDomain v t⟩) ∧
    ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s : ℝ => S s.toNNReal (v : E))
        (S.generator ⟨S t.toNNReal (v : E), S.operator_mem_generatorDomain v t.toNNReal⟩) t := by
  refine ⟨S.continuous _, ?_, ?_⟩
  · simpa only [S.generator_operator] using S.continuous (S.generator v)
  · intro t ht
    rw [S.generator_operator]
    exact S.hasDerivAt_operator_toNNReal v ht

/-- Generator equation and energy, assuming the resolvent statement. -/
theorem dissGenerator_cond (h_resolvent : dissResolventStmt)
    (d : ℕ) (hd : 2 ≤ d) (gamma : ℝ)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v})
    (S : StronglyContinuousContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
    (hS : isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hg j nu) S)
    (v : S.generatorDomain) :
    ∃ D : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
      HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (D x)) ∧
      (∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
        (∫ x, S.generator v x * phi x) =
          -(∫ x, vecDot
            (matVecMul (nu.1 • (1 : Mat d) + anchoredStream hg j x) (WithLp.ofLp (D x)))
            (fun i => fderiv ℝ (⇑phi) x (basisVec i)))) ∧
      ⟪S.generator v, v.1⟫_ℝ = -nu.1 * ‖D‖ ^ 2 := by
  obtain ⟨h_exists, h_laplace, h_energy⟩ := h_resolvent
  let shift : PositiveShift := ⟨1, zero_lt_one⟩
  let f := (shift : ℝ) • v.1 - S.generator v
  obtain ⟨u, hu, _⟩ := h_exists d hd gamma hg j nu shift shift.2 f
  have hv : u.1 = v.1 := by
    rw [(h_laplace d hd gamma hg j nu shift shift.2 f u hu S hS).2]
    simp_rw [← S.laplaceIntegrand_apply (shift : ℝ) f, ← S.resolvent_apply shift f]
    exact S.resolvent_smul_sub_generator shift v
  have henergy := h_energy d hd gamma hg j nu shift shift.2 f u hu
  obtain ⟨hgrad, hweak⟩ := hu
  rw [hv] at hgrad hweak henergy
  refine ⟨u.2, hgrad, ?_, ?_⟩
  · intro phi
    have hphi : MemLp (⇑phi) 2 (volume.restrict (Set.univ : Set (Vec d))) :=
      phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport
    let p := hphi.toLp phi
    have hpair (z : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
        ⟪z, p⟫_ℝ = ∫ x, z x * phi x := by
      rw [L2.inner_def, setIntegral_univ]
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ x ∂volume, p x = phi x from by
        exact ((ae_restrict_iff' MeasurableSet.univ).mp hphi.coeFn_toLp).mono
          (fun _ hx => hx (Set.mem_univ _))] with x hx
      simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    have he := hweak phi
    rw [← hpair, ← hpair, show f = (shift : ℝ) • v.1 - S.generator v from rfl,
      inner_sub_left, real_inner_smul_left] at he
    rw [← hpair]
    linarith only [he]
  · have hpair (a b : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))) :
        ⟪a, b⟫_ℝ = ∫ x, a x * b x := by
      rw [L2.inner_def, setIntegral_univ]
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hpair, show f = (shift : ℝ) • v.1 - S.generator v from rfl,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at henergy
    linarith only [henergy]

end SpontaneousStochasticity.Scalar
