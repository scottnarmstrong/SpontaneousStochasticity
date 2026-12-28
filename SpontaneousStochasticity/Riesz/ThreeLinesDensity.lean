module

public import SpontaneousStochasticity.Riesz.ThreeLinesDuality
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The scalar three-lines estimate on the common L² domain

Ported from IsotropicDrift@d432fc42e448244dbb5143eb474c716d49c50ddc: lean/IsotropicDrift/Proofs/GraphNodesB/l_rough_interpolate.lean
The approximation and Fatou step apply to any complex scalar operator continuous on L².
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A common scalar operator bound at two and q holds for all intervening
exponents on the intersection with L². -/
theorem riesz_threeLines_memLp_eLpNorm_le {M : ℝ} (hM : 0 < M) (S : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ)
    (hScont : Continuous S) {p q : ℝ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : 2 < q)
    (hS : ∀ r : ℝ, (r = 2 ∨ r = q) → ∀ G : Lp ℂ 2 μ,
      MemLp (⇑G) (ENNReal.ofReal r) μ →
      MemLp (⇑(S G)) (ENNReal.ofReal r) μ ∧
        lpNorm (⇑(S G)) (ENNReal.ofReal r) μ ≤ M * lpNorm (⇑G) (ENNReal.ofReal r) μ)
    (G : Lp ℂ 2 μ) (hG : MemLp (⇑G) (ENNReal.ofReal p) μ) :
    MemLp (⇑(S G)) (ENNReal.ofReal p) μ ∧
      eLpNorm (⇑(S G)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M * eLpNorm (⇑G) (ENNReal.ofReal p) μ := by
  suffices h : eLpNorm (⇑(S G)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal M * eLpNorm (⇑G) (ENNReal.ofReal p) μ by
    exact ⟨h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top), h⟩
  have hpE : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hGm : Measurable (G : X → ℂ) := (Lp.stronglyMeasurable G).measurable
  let H (n : ℕ) : SimpleFunc X (ℂ) :=
    SimpleFunc.approxOn G hGm univ 0 (mem_univ _) n
  have hH2 (n : ℕ) : MemLp (H n) 2 μ :=
    SimpleFunc.memLp_approxOn hGm (Lp.memLp G) (mem_univ _) MemLp.zero n
  have htend {r : ℝ≥0∞} (hr : r ≠ ⊤) (hGr : MemLp G r μ) :
      Tendsto (fun n => eLpNorm (⇑(H n) - ⇑G) r μ) atTop (𝓝 0) := by
    refine SimpleFunc.tendsto_approxOn_Lp_eLpNorm hGm (mem_univ _) hr
      (Eventually.of_forall fun x => by simp) ?_
    simpa using hGr.eLpNorm_lt_top
  have hL2 : Tendsto (fun n => (hH2 n).toLp _) atTop (𝓝 G) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (htend ENNReal.ofNat_ne_top (Lp.memLp G)).congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hH2 n).coeFn_toLp] with x hx
    rw [Pi.sub_apply, Pi.sub_apply, hx]
  have hR : Tendsto (fun n => S ((hH2 n).toLp _)) atTop
      (𝓝 (S G)) :=
    (hScont.tendsto G).comp hL2
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hR).exists_seq_tendsto_ae
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
    (fun k => Lp.aestronglyMeasurable (S ((hH2 (ns k)).toLp _))) _
    (Lp.aestronglyMeasurable (S G)) hae
  refine hfatou.trans ?_
  have hbound (k : ℕ) :
      eLpNorm (S ((hH2 (ns k)).toLp _)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal M * (eLpNorm (⇑(H (ns k)) - ⇑G) (ENNReal.ofReal p) μ +
          eLpNorm G (ENNReal.ofReal p) μ) := by
    refine (riesz_threeLines_eLpNorm_simple hM S hp hpq hq hS (hH2 (ns k))).trans
      (mul_le_mul_right ?_ _)
    have h := eLpNorm_add_le (μ := μ) (f := ⇑(H (ns k)) - ⇑G) (g := ⇑G)
      (p := ENNReal.ofReal p) (ENNReal.one_le_ofReal.mpr (by linarith only [hp]))
    rwa [sub_add_cancel] at h
  have hlim : Tendsto (fun k => ENNReal.ofReal M *
      (eLpNorm (⇑(H (ns k)) - ⇑G) (ENNReal.ofReal p) μ +
        eLpNorm G (ENNReal.ofReal p) μ)) atTop
      (𝓝 (ENNReal.ofReal M * eLpNorm G (ENNReal.ofReal p) μ)) := by
    have h := ((htend hpE hG).comp hns.tendsto_atTop).add_const
      (eLpNorm G (ENNReal.ofReal p) μ)
    rw [zero_add] at h
    exact ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  exact (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hlim.liminf_eq

end SpontaneousStochasticity.Riesz
