module

public import SpontaneousStochasticity.Viscous.Data.Series
public import Algsuperdiff.Section5.Support.CoefficientMeasurable

/-! # Measurability of the anchored stream on compact sets -/

public section

namespace SpontaneousStochasticity.Viscous

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support Filter Homogenization
open scoped Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)

/-- The anchored stream restricted to a compact carrier. -/
@[expose] noncomputable def anchoredStreamRestrict (K : Set (Vec d)) (j : OmegaReg d gamma) :
    C(K, Mat d) :=
  ⟨fun x => anchoredStream hgamma j x, (anchoredStream_continuous hgamma j).comp
    continuous_subtype_val⟩

theorem anchoredStreamRestrict_apply (K : Set (Vec d)) (j : OmegaReg d gamma) (x : K) :
    anchoredStreamRestrict hgamma K j x = anchoredStream hgamma j x :=
  rfl

private theorem measurable_regularShell (K : Set (Vec d)) [CompactSpace K] (n : ℤ) :
    Measurable (fun j : OmegaReg d gamma => shellRestrict K (j.1 n)) :=
  (measurable_shellRestrict K).comp ((measurable_pi_apply n).comp measurable_subtype_coe)

private theorem measurable_anchoredShellConstant (K : Set (Vec d)) [CompactSpace K]
    (n : ℤ) :
    Measurable (fun j : OmegaReg d gamma => ContinuousMap.const K (j.1 n 0)) := by
  exact (ContinuousMap.continuous_const' (X := K)).measurable.comp
    ((ShellField.measurable_eval 0).comp
      ((measurable_pi_apply n).comp measurable_subtype_coe))

private theorem tendsto_restrict_of_tendstoLocallyUniformly (K : Set (Vec d))
    (hK : IsCompact K) [CompactSpace K] {f : ℕ → C(K, Mat d)} {g : C(K, Mat d)}
    {F : ℕ → Vec d → Mat d} {G : Vec d → Mat d}
    (hf : ∀ n (x : K), f n x = F n x) (hg : ∀ x : K, g x = G x)
    (h : TendstoLocallyUniformly F G atTop) : Tendsto f atTop (𝓝 g) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hlocal := (tendstoLocallyUniformlyOn_univ.mpr h).mono (Set.subset_univ K)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp hlocal
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu (ε / 2) hhalf)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (ContinuousMap.dist_le hhalf.le).2
  intro x
  rw [hf, hg, dist_comm]
  exact (hN n hn x x.2).le

/-- On each compact carrier, the anchored stream is Borel in the regular sample. -/
theorem measurable_anchoredStreamRestrict (K : Set (Vec d)) (hK : IsCompact K)
    [CompactSpace K] : Measurable (anchoredStreamRestrict (d := d) hgamma K) := by
  let S : ℕ → OmegaReg d gamma → C(K, Mat d) := fun N j =>
    ∑ m ∈ Finset.range N, shellRestrict K (j.1 (-(m : ℤ)))
  let T : ℕ → OmegaReg d gamma → C(K, Mat d) := fun N j =>
    ∑ m ∈ Finset.range N, (shellRestrict K (j.1 ((m : ℤ) + 1)) -
      ContinuousMap.const K (j.1 ((m : ℤ) + 1) 0))
  refine measurable_of_tendsto_metrizable (f := fun N j => S N j + T N j) (fun N => ?_)
    (tendsto_pi_nhds.2 fun j => ?_)
  · exact (Finset.measurable_sum (Finset.range N) fun m _ => measurable_regularShell K (-(m : ℤ))).add
      (Finset.measurable_sum (Finset.range N) fun m _ => (measurable_regularShell K ((m : ℤ) + 1)).sub
        (measurable_anchoredShellConstant K ((m : ℤ) + 1)))
  · let s : C(K, Mat d) := ⟨fun x => anchoredStream_rough j x,
      (anchoredStream_rough_continuous hgamma j).comp continuous_subtype_val⟩
    let t : C(K, Mat d) := ⟨fun x => anchoredStream_smooth j x,
      (anchoredStream_smooth_continuous hgamma j).comp continuous_subtype_val⟩
    have hs : Tendsto (fun N => S N j) atTop (𝓝 s) :=
      tendsto_restrict_of_tendstoLocallyUniformly K hK
        (fun N x => by simp only [S, ContinuousMap.sum_apply]; rfl)
        (fun _ => rfl) (anchoredStream_rough_tendstoLocallyUniformly hgamma j)
    have ht : Tendsto (fun N => T N j) atTop (𝓝 t) :=
      tendsto_restrict_of_tendstoLocallyUniformly K hK
        (fun N x => by simp only [T, ContinuousMap.sum_apply,
          ContinuousMap.sub_apply, ContinuousMap.const_apply]; rfl)
        (fun _ => rfl) (anchoredStream_smooth_tendstoLocallyUniformly hgamma j)
    have heq : s + t = anchoredStreamRestrict hgamma K j := by
      ext x i k
      exact congrFun (congrFun (anchoredStream_eq_rough_add_smooth hgamma j x).symm i) k
    rw [← heq]
    exact hs.add ht

end SpontaneousStochasticity.Viscous
