module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Defects.Limit
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.Domain.ZeroExtension
import SpontaneousStochasticity.Endpoint.DerivativeBesselMap

/-! # The full viscosity limit on a Dirichlet cube

Lemma 10.7 bounds the zero extensions of the potentials. Zero trace allows
differentiation across the boundary without a boundary distribution.
-/

public section

namespace SpontaneousStochasticity.CurrentResults.Defects

open CurrentOperatorLimit Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ}

/-- The Bessel bound for a zero extension controls every component of
the extended gradient, with a constant uniform over the potentials. -/
private theorem derivative_bound {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    (hb : Bornology.IsBounded Q) (q C : ℝ) :
    ∃ B : ℝ, ∀ z : H10Function Q,
      HasSobolevNormLE (1 - q) (Q.indicator (⇑z.toH1Function.toScalarL2)) C →
      ∀ i, HasSobolevNormLE (-q) (Q.indicator (fun x => z.toH1Function.grad x i)) B := by
  choose T hT using fun i : Fin d =>
    Endpoint.exists_bessel_derivative_clm (1 - q) (EuclideanSpace.basisFun (Fin d) ℝ i)
  refine ⟨∑ j, ‖T j‖ * |C|, ?_⟩
  intro z hz i
  obtain ⟨U, V, hU, hV, hC⟩ := hz
  have he : U = oplimitZeroExtendL2 hQ z.toH1Function.toScalarL2 :=
    Lp.ext (Filter.EventuallyEq.trans hU
      (Filter.EventuallyEq.symm (oplimitZeroExtendL2_ae hQ _)))
  rw [he] at hV
  let g := Q.indicator (fun x => z.toH1Function.grad x i)
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hQ).2 (z.toH1Function.grad_memL2 i)
  have hgc : MemLp (fun x : EuclideanSpace ℝ (Fin d) => Complex.ofReal (g (WithLp.ofLp x)))
      2 volume := (hg.comp_measurePreserving (PiLp.volume_preserving_ofLp _)).ofReal
  let G := hgc.toLp _
  have hder := Domain.domain_dirichlet_fourier_derivative hQ hb z i G hgc.coeFn_toLp
  have h := hT i V _ hV
  rw [show 1 - q - 1 = -q by ring, hder] at h
  refine ⟨G, T i V, hgc.coeFn_toLp, h, ?_⟩
  exact ((T i).le_opNorm V).trans ((mul_le_mul_of_nonneg_left
    (hC.trans (le_abs_self _)) (norm_nonneg _)).trans
      (Finset.single_le_sum (f := fun j => ‖T j‖ * |C|)
        (fun j _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)))

/-- On a cube, the sixfold cost bound in Step 2 of Lemma 10.9 yields
the same limit along the full positive viscosity filter. -/
theorem cube_limit (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ) (M : ℕ+)
    (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ ν : PosReal, ν.1 ≤ 1 → ∀ t : DirichletTrial (triadicCube d M),
      HasSobolevNormLE (1 - 3 * γ / 4) (extendedPotential t)
        (C * Real.sqrt (‖potential t‖ ^ 2 + ‖t.2.1.2‖ ^ 2 +
          (currentEnergy hg k ν t.1.toH1Function t.2).toReal))) :
    let Q := triadicCube d M
    ∀ u v, UnitApproximation (anchoredStream hg k) Q u v →
    ∀ w : PosReal → H1Function (Q : Set (Vec d)),
    (∀ r, UnitSolution (anchoredStream hg k) Q (u - v) r (w r)) →
    ∀ χ ζ : 𝓓(Q, ℝ), tsupport (⇑χ) ⊆ interior {x | ζ x = 1} →
    ∀ D, IsLocalDissipation γ (anchoredStream hg k) u v χ D →
      Tendsto (fun r : PosReal => ∫ x in (Q : Set (Vec d)),
        χ x * r.1 * vecNormSq ((w r).grad x)) rightZero (𝓝 D) := by
  intro Q u v ha w hw χ ζ hχζ D hD
  let : rightZero.IsCountablyGenerated := by unfold rightZero; infer_instance
  apply tendsto_iff_seq_tendsto.mpr
  intro ν hν
  have hν' : Tendsto (fun n => (ν n).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hν).mono_right nhdsWithin_le_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hν'.eventually (ge_mem_nhds zero_lt_one))
  apply (tendsto_add_atTop_iff_nat N).mp
  obtain ⟨B, hB⟩ := derivative_bound Q.isOpen.measurableSet
    (cube_domain d M).isBoundedDomain.isBounded (3 * γ / 4) (C * Real.sqrt (6 * ‖u - v‖ ^ 2))
  refine limit_of_gradient hg k ha hw χ ζ hχζ hD M le_rfl ζ.tsupport_subset
    (fun n => ν (n + N)) ((tendsto_add_atTop_iff_nat N).mpr hν) B ?_
  intro n Q' z J hz hJ he
  obtain ⟨z₀, hz₀⟩ := (hw (ν (n + N))).1 ⟨M, rfl⟩
  change z₀.toH1Function = z at hz₀
  have hcost : ‖z.toScalarL2‖ ^ 2 + ‖J.1.2‖ ^ 2 +
      (currentEnergy hg k (ν (n + N)) z J).toReal ≤ 6 * ‖u - v‖ ^ 2 := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hJ 2
    change (currentEnergy hg k (ν (n + N)) z J).toReal ≤ _ at he
    linarith only [h₁, h₂, he]
  have hpot := hs (ν (n + N)) (hN _ (Nat.le_add_left N n)) (z₀, J)
  unfold extendedPotential potential at hpot
  dsimp only at hpot
  rw [hz₀] at hpot
  obtain ⟨U, V, hU, hV, hnorm⟩ := hpot
  have hbound : HasSobolevNormLE (1 - 3 * γ / 4)
      ((Q : Set (Vec d)).indicator (⇑z.toScalarL2)) (C * Real.sqrt (6 * ‖u - v‖ ^ 2)) :=
    ⟨U, V, hU, hV, hnorm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcost) hC)⟩
  have hh := hB z₀
  rw [hz₀] at hh
  exact hh hbound

end SpontaneousStochasticity.CurrentResults.Defects
