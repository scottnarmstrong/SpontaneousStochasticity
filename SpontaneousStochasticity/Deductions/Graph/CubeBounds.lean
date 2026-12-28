module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.Deductions.Graph.Cutoff
import SpontaneousStochasticity.Deductions.Graph.Physical
import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import SpontaneousStochasticity.Rigidity.Energy
import SpontaneousStochasticity.Twoform.Flux
import SpontaneousStochasticity.Yaglom.Local.Sobolev

/-! # The uniform Sobolev bound for zero extensions of unit solutions -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open CurrentResults Cellprob Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open CurrentOperatorLimit
open scoped ENNReal Topology

variable {d : ℕ} {γ : ℝ}

private theorem dyadic_tendsto : Tendsto cellDyadicViscosity atTop rightZero := by
  rw [rightZero, tendsto_comap_iff]
  change Tendsto (fun i : ℕ => ((2 : ℝ) ^ i)⁻¹) atTop (𝓝[>] (0 : ℝ))
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)

private theorem dyadic_le_one (n : ℕ) : (cellDyadicViscosity n).1 ≤ 1 := by
  change ((2 : ℝ) ^ n)⁻¹ ≤ 1
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- The physical trial associated with a unit solution has total cost bounded
by six times the square of the norm of the load. -/
theorem unit_trial_bound (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (M : ℕ+) (ν : PosReal)
    (f : ScalarL2 (triadicCube d M : Set (Vec d)))
    (w : H1Function (triadicCube d M : Set (Vec d)))
    (hw : UnitSolution (anchoredStream hg k) (triadicCube d M) f ν w)
    (hn : ‖w.toScalarL2‖ ≤ ‖f‖)
    (he : 2 * ν.1 * ‖w.gradToHilbertVectorL2‖ ^ 2 ≤ ‖f‖ ^ 2) :
    ∃ t : DirichletTrial (triadicCube d M), potential t = w.toScalarL2 ∧
      ‖potential t‖ ^ 2 + ‖t.2.1.2‖ ^ 2 +
        (currentEnergy hg k ν t.1.toH1Function t.2).toReal ≤ 6 * ‖f‖ ^ 2 := by
  let Q : Book.Ch02.Domain d := ⟨(triadicCube d M : Set (Vec d)),
    Resolvent.killed_openCube_domain 0 ((3 : ℝ) ^ M.val), cube_nonempty d M⟩
  obtain ⟨z, hz⟩ := hw.1 ⟨M, rfl⟩
  obtain ⟨j, hj, _, hdiv⟩ := unit_local_current hg k ν Q (Set.Subset.rfl) f
    w.toScalarL2 w hw.2
  have hdiv' : ‖j.1.2‖ ≤ 2 * ‖f‖ := hdiv.trans (by linarith only [hn])
  subst w
  let t : DirichletTrial (triadicCube d M) := (z, j)
  refine ⟨t, rfl, ?_⟩
  have hEn := (Rigidity.rigidity_currentEnergy_of_physical hg k ν z.toH1Function j
    (by filter_upwards [hj] with x hx
        rw [hx, Twoform.twoform_matVecMul_viscous]
        rfl)).1
  have hnorm : (eLpNorm (fun x => WithLp.toLp 2 (z.toH1Function.grad x)) 2
      (volume.restrict (triadicCube d M : Set (Vec d)))).toReal =
      ‖z.toH1Function.gradToHilbertVectorL2‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae z.toH1Function.coeFn_gradToHilbertVectorL2]
    rfl
  have henergy : (currentEnergy hg k ν z.toH1Function j).toReal ≤ ‖f‖ ^ 2 := by
    rw [hEn, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal ν.2.le, ENNReal.toReal_ofNat, hnorm]
    exact he
  change ‖z.toH1Function.toScalarL2‖ ^ 2 + ‖j.1.2‖ ^ 2 +
    (currentEnergy hg k ν z.toH1Function j).toReal ≤ _
  have hn₂ := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hd₂ := pow_le_pow_left₀ (norm_nonneg _) hdiv' 2
  calc
    _ ≤ ‖f‖ ^ 2 + (2 * ‖f‖) ^ 2 + ‖f‖ ^ 2 :=
      add_le_add (add_le_add hn₂ hd₂) henergy
    _ = 6 * ‖f‖ ^ 2 := by ring

/-- Lemma 10.9(i). The estimate on all physical unit trials passes to the
zero extension of the limiting potential. -/
theorem cube_bounds (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (L : Vec d → PathLaw d)
    (hApprox : ∀ M : ℕ+, ∀ u v, HasPathGeneratorValue L (triadicCube d M) u v →
        UnitApproximation (anchoredStream hg k) (triadicCube d M) u v)
    (hsob : ∀ M : ℕ+, ∀ s : ℝ, 0 < s → s < 1 - γ / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : PosReal, ν.1 ≤ 1 →
        ∀ t : DirichletTrial (triadicCube d M),
          let E := currentEnergy hg k ν t.1.toH1Function t.2
          E < ⊤ ∧ HasSobolevNormLE s (extendedPotential t)
            (C * Real.sqrt (‖potential t‖ ^ 2 + ‖t.2.1.2‖ ^ 2 + E.toReal))) :
    CubeBounds γ L := by
  intro s hs M
  let q := max s (1 / 2)
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right ..)
  have hq' : q < 1 - γ / 2 := max_lt hs (by linarith only [hg.2])
  obtain ⟨C, hC, h⟩ := hsob M q hq hq'
  refine ⟨C * Real.sqrt 6, by positivity, ?_⟩
  intro u v hu
  obtain ⟨w, hw, hsol⟩ := hApprox M u v hu
  have hseq (n : ℕ) :
      HasSobolevNormLE q ((triadicCube d M : Set (Vec d)).indicator (⇑(w (cellDyadicViscosity n)).toScalarL2))
        (C * Real.sqrt 6 * ‖u - v‖) := by
    let ν := cellDyadicViscosity n
    obtain ⟨t, ht, ht'⟩ := unit_trial_bound hg k M ν (u - v) (w ν)
      (hsol ν).1 (hsol ν).2.1 (hsol ν).2.2.1
    have hbound := (h ν (dyadic_le_one n) t).2
    unfold extendedPotential at hbound
    rw [ht] at hbound ht'
    apply local_sobolev_weaken hbound
    calc
      _ ≤ C * Real.sqrt (6 * ‖u - v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht') hC
      _ = C * Real.sqrt 6 * ‖u - v‖ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _), mul_assoc]
  exact local_sobolev_lower (le_max_left s _) (hasSobolevNormLE_zeroExtend_of_tendsto
    (triadicCube d M).isOpen.measurableSet q (fun n => (w (cellDyadicViscosity n)).toScalarL2)
    u (hw.comp dyadic_tendsto) _ hseq)

end SpontaneousStochasticity.Deductions.Graph
