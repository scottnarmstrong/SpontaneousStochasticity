module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
import SpontaneousStochasticity.CurrentResults.Cutoffs.Geometry
import SpontaneousStochasticity.CurrentResults.Cutoffs.Localization
import SpontaneousStochasticity.CurrentResults.Cutoffs.Physical
import SpontaneousStochasticity.Cellprob.CellEvent
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Deductions.Graph.Physical
import SpontaneousStochasticity.Yaglom.Local.Sobolev

/-! # The uniform cutoff bound for a fixed regular stream -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open CurrentResults CurrentResults.Cutoffs Cellprob Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open Interfaces.Closed
open scoped Distributions ENNReal Topology

variable {d : ℕ}

theorem cube_nonempty (d : ℕ) (M : ℕ+) :
    (triadicCube d M : Set (Vec d)).Nonempty := by
  change (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)).Nonempty
  rw [Classical.openCube_eq_supBall 0 (by positivity)]
  exact ⟨0, Metric.mem_ball_self (by positivity)⟩

theorem bounded_indices {K : ℕ → ℝ≥0∞} (hK : GoodFactors K) :
    ∃ (I : ℕ → ℕ) (U : ℝ), 1 ≤ U ∧
      Tendsto (fun n => cellDyadicViscosity (I n)) atTop rightZero ∧
      ∀ n, 1 ≤ (K (I n)).toReal ∧ (K (I n)).toReal ≤ U := by
  obtain ⟨U, I, hU, hm, hb⟩ := cellprob_bounded_dyadic_subsequence hK.2.1
  have ht : Tendsto cellDyadicViscosity atTop rightZero := by
    rw [rightZero, tendsto_comap_iff]
    change Tendsto (fun i : ℕ => ((2 : ℝ) ^ i)⁻¹) atTop (𝓝[>] (0 : ℝ))
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)
  have hlo (i : ℕ) : 1 ≤ (K i).toReal := ENNReal.toReal_one.symm.trans_le
    (ENNReal.toReal_mono (hK.1 i).2.ne (hK.1 i).1)
  have hhi (n : ℕ) := ENNReal.toReal_mono hU.ne (hb n)
  exact ⟨I, U.toReal, (hlo _).trans (hhi 0), ht.comp hm.tendsto_atTop,
    fun n => ⟨hlo _, hhi n⟩⟩

/-- Lemma 10.9(i). The bounded subsequence can depend on the target order
and growth exponent. It is common to all domains, sources and windows. -/
theorem graph_cutoff {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (L : Vec d → PathLaw d)
    (hApprox : ∀ G : Opens (Vec d), Interfaces.Domain.isScalarGeneratorDomainSet G →
      ∀ u v, HasPathGeneratorValue L G u v →
        UnitApproximation (anchoredStream hg k) G u v)
    (F : ℝ → ℝ) (B : ℝ → ℝ → ℝ) (hB : ∀ a t, 0 ≤ B a t)
    (hc : ∀ a δ : ℝ, γ < a → a ≤ 1 / 2 → 0 < δ →
      ∃ K : ℕ → ℝ≥0∞, GoodFactors K ∧ ∀ (i : ℕ) (M : ℕ+),
        GradientBounds hg k (cellDyadicViscosity i) M
          ((3 : ℝ) ^ (δ * M.val) * (K i).toReal) a (F a) (B a)) :
    CutoffBounds γ L := by
  intro s hs δ hδ
  obtain ⟨θ, hlo, hhi⟩ := exists_between (show γ / 2 < min γ (1 - s) from
    lt_min (half_lt_self hg.1) (by linarith only [hs]))
  have hθγ := (lt_min_iff.mp hhi).1
  have hθ : 0 < θ := (half_pos hg.1).trans hlo
  have hθ' : θ < 1 := by linarith only [hθγ, hg.2]
  let t := 1 - θ
  have hst : s ≤ t := by unfold t; linarith only [(lt_min_iff.mp hhi).2]
  have ht : 0 < t := sub_pos.mpr hθ'
  obtain ⟨a, ha, ha'⟩ := exists_between (show γ < 2 * θ by linarith only [hlo])
  have hat : t < 1 - a / 2 := by unfold t; linarith only [ha']
  obtain ⟨K, hK, hgrad⟩ := hc a δ ha (by linarith only [ha', hθγ, hg.2]) hδ
  obtain ⟨I, U, hU, hν, hb⟩ := bounded_indices hK
  obtain ⟨C, hC, hloc⟩ := localization_limit (d := d) hθ hθ'
  let ν := fun n => cellDyadicViscosity (I n)
  let D := 1 + 3 * B a t
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (by norm_num) (hB a t))
  refine ⟨C * D * (6 ^ δ * U), by positivity, ?_⟩
  intro G hG u z hu ρ hρ ζ hsupp X Y hX hY
  obtain ⟨M, hζW, hWG, hm⟩ := containing_cube hG hρ ζ hsupp
  let W := (triadicCube d M : Set (Vec d))
  have hW : IsOpenBoundedConvexDomain W :=
    Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)
  let Q : Book.Ch02.Domain d := ⟨W, hW, cube_nonempty d M⟩
  let f := u - z
  obtain ⟨w, hv, hw⟩ := hApprox G hG u z hu
  let v (r : PosReal) := (w r).toScalarL2
  let S := 6 ^ δ * U * ρ ^ δ
  have hscale (n : ℕ) := scale_bound hδ hρ hm (hb n).1 (hb n).2
  have hS : 1 ≤ S := (hscale 0).1.trans (hscale 0).2
  have hvR (n : ℕ) : ‖v (ν n)‖ ≤ D * S * ‖f‖ :=
    (hw (ν n)).2.1.trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le hD hS))
  have hcR (n : ℕ) (i : Fin d) :
      HasSobolevNormLE (-θ) (W.indicator (fun x => (w (ν n)).grad x i)) (D * S * ‖f‖) := by
    obtain ⟨hweak, hn, he, _⟩ := hw (ν n)
    obtain ⟨J, hphys, _, hdiv⟩ := unit_local_current hg k (ν n) Q hWG f (v (ν n))
      (w (ν n)) hweak.2
    have hdiv' : ‖J.1.2‖ ≤ 2 * ‖f‖ := hdiv.trans (by linarith only [hn])
    rw [show -θ = t - 1 by unfold t; ring]
    exact physical_gradient ht hat (hB a t) (hscale n).1 (hscale n).2 (hgrad (I n) M)
      hWG f (w (ν n)) J hphys he hdiv' i
  have h := hloc hW hWG ζ hζW X Y hX hY (fun n => v (ν n)) u (hv.comp hν)
    (fun n => w (ν n)) (fun _ => rfl) _ hvR hcR
  apply local_sobolev_lower hst
  rw [show C * D * (6 ^ δ * U) * ρ ^ δ * (X + Y) * ‖u - z‖ =
    C * (X + Y) * (D * S * ‖f‖) by unfold S f; ring]
  exact h

end SpontaneousStochasticity.Deductions.Graph
