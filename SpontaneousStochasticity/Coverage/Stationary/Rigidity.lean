module

public import SpontaneousStochasticity.Coverage.Stationary.LocalCurrent
public import SpontaneousStochasticity.Rigidity.Order
public import SpontaneousStochasticity.Statements.Defs.DirichletTrial
public import MarkovProcess.Semigroup.Resolvent
import SpontaneousStochasticity.Trace.Density

/-! # The hypotheses of local rigidity for stationary resolvents

Rigidity uses viscosities in `(0, 1]` and the pullback of the ordinary
neighborhood filter of zero to that subtype. The whole-space resolvent
limits use the pullback of the right-hand neighborhood filter. The inclusion
of viscosity subtypes takes the first filter to the second.

Restriction to a cube bounds the local gradient norm by the whole-space norm.
This passes vanishing viscosity-weighted energy to the cube.
-/

public section

namespace SpontaneousStochasticity.Coverage

open Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set
open Interfaces.Energyform
open scoped ENNReal Topology

variable {d : ℕ}

private theorem stationary_eLpNorm_restrict_sub_le (Q : Set (Vec d))
    (u v : ScalarL2 (Set.univ : Set (Vec d))) :
    eLpNorm (fun x => u x - v x) 2 (volume.restrict Q) ≤ ENNReal.ofReal ‖u - v‖ := by
  let μ : Measure (Vec d) := volume.restrict univ
  have hμ : volume.restrict Q ≤ μ := Measure.restrict_mono (subset_univ _) le_rfl
  calc
    _ ≤ eLpNorm (fun x => u x - v x) 2 μ := eLpNorm_mono_measure _ hμ
    _ = ‖u - v‖ₑ := (eLpNorm_congr_ae (Lp.coeFn_sub u v)).symm.trans (Lp.enorm_def _).symm
    _ = _ := (ofReal_norm _).symm

/-- On each cube the weak resolvents have the physical current and the convergence
required in the vanishing-dissipation rigidity argument. -/
theorem stationary_cube_current_limits (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (lam : PositiveShift) (f u : ScalarL2 (Set.univ : Set (Vec d)))
    (uNu : Ioi (0 : ℝ) → ScalarL2 (Set.univ : Set (Vec d)) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hweak : ∀ nu, isWholeSpaceWeakResolvent hg j nu lam f (uNu nu))
    (hconv : Tendsto (fun nu => (uNu nu).1)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u))
    (hvan : Tendsto (fun nu => nu.1 * ‖(uNu nu).2‖ ^ 2)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) (M : ℕ+) :
    let Q := SpontaneousStochasticity.triadicCube d M
    let μ := volume.restrict (Q : Set (Vec d))
    let l := comap (Subtype.val : Rigidity.RigidityViscosity → ℝ) (𝓝 (0 : ℝ))
    ∃ (v : Rigidity.RigidityViscosity → H1Function (Q : Set (Vec d)))
      (J : Rigidity.RigidityViscosity → CurrentWithDivergence Q),
      (∀ nu, ∀ᵐ x ∂μ, (J nu).1.1 x =
        nu.1 • WithLp.toLp 2 ((v nu).grad x) +
          WithLp.toLp 2 (matVecMul (anchoredStream hg j x) ((v nu).grad x))) ∧
      (∀ nu, ‖(J nu).1.2‖ ≤ 2 * ‖f‖) ∧
      Tendsto (fun nu => eLpNorm (fun x => (v nu).toFun x - u x) 2 μ) l (𝓝 0) ∧
      Tendsto (fun nu => nu.1 *
        (eLpNorm (fun x => WithLp.toLp 2 ((v nu).grad x)) 2 μ).toReal ^ 2) l (𝓝 0) := by
  intro Q μ l
  let small (nu : Rigidity.RigidityViscosity) : Ioi (0 : ℝ) := ⟨nu.1, nu.2.1⟩
  have hs : Tendsto small l (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_comap, Eventually.of_forall fun nu => nu.2.1⟩)
  have hQ : IsOpenBoundedConvexDomain (Q : Set (Vec d)) :=
    Trace.trace_openCube_domain 0 ((3 : ℝ) ^ (M : ℕ))
  choose v J hv hgrad hJ hload using fun nu : Rigidity.RigidityViscosity =>
    stationary_local_current hd lam.2 (hweak (small nu)) Q hQ
  refine ⟨v, J, hJ, hload, ?_, ?_⟩
  · have hn := ((hconv.comp hs).sub (tendsto_const_nhds (x := u))).norm
    rw [sub_self, norm_zero] at hn
    have h := ENNReal.tendsto_ofReal hn
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun nu => ?_
    rw [hv nu]
    exact stationary_eLpNorm_restrict_sub_le (Q : Set (Vec d)) (uNu (small nu)).1 u
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hvan.comp hs)
      (fun nu => mul_nonneg nu.2.1.le (sq_nonneg _)) fun nu => ?_
    rw [hgrad nu]
    simp only [WithLp.toLp_ofLp]
    apply mul_le_mul_of_nonneg_left _ nu.2.1.le
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ 2
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- A positive-shift semigroup resolvent vanishes only on the zero datum. -/
theorem stationary_datum_eq_zero_of_resolvent_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : StronglyContinuousContractionSemigroup E) (lam : PositiveShift) (f : E)
    (h : S.resolvent lam f = 0) : f = 0 := by
  have hz : (0 : E) ∈ S.generatorDomain := S.generatorDomain.zero_mem
  have he := S.generator_eq_of_resolvent_eq lam hz h
  have hzero : (⟨(0 : E), hz⟩ : S.generatorDomain) = 0 := rfl
  rw [hzero, map_zero, smul_zero, zero_sub, eq_comm, neg_eq_zero] at he
  exact he

end SpontaneousStochasticity.Coverage
