module

public import Homogenization.Ambient.Euclidean
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # Extending a Euclidean Hölder representative to the closure -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization Set
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem holderlocal_euclideanDist_continuous :
    Continuous (fun p : Vec d × Vec d => euclideanDist p.1 p.2) := by
  have h : Continuous (HilbertVec.ofVec : Vec d → HilbertVec d) := PiLp.continuous_toLp 2 _
  simp only [euclideanDist_eq_norm_sub_ofVec]
  exact ((h.comp continuous_fst).sub (h.comp continuous_snd)).norm

/-- Extending a local representative from the open tile preserves the
Euclidean Hölder constant on its closure. -/
theorem exists_closed_holderlocal_representative {S : Set (Vec d)} {f : Vec d → ℝ}
    {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K * euclideanDist x y ^ α) :
    ∃ g : Vec d → ℝ, EqOn g f S ∧ ContinuousOn g (closure S) ∧
      ∀ x ∈ closure S, ∀ y ∈ closure S, |g x - g y| ≤ K * euclideanDist x y ^ α := by
  classical
  let L : ℝ≥0 := ⟨K * (d : ℝ) ^ α, by positivity⟩
  let a : ℝ≥0 := ⟨α, hα.le⟩
  have hhold : HolderOnWith L a f S := by
    intro x hx y hy
    rw [edist_dist, edist_dist, Real.dist_eq]
    change ENNReal.ofReal |f x - f y| ≤ _ * ENNReal.ofReal (dist x y) ^ α
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le]
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal (K * (d : ℝ) ^ α) *
      ENNReal.ofReal (dist x y ^ α)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh : euclideanDist x y ≤ d * dist x y := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec, dist_eq_norm]
      exact HilbertVec.norm_ofVec_le_mul_norm _
    calc
      _ ≤ K * euclideanDist x y ^ α := hf x hx y hy
      _ ≤ K * ((d : ℝ) * dist x y) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (euclideanDist_nonneg _ _) hh hα.le) hK
      _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) dist_nonneg, mul_assoc]
  have hu : UniformContinuous (fun x : S => f x) := (hhold.uniformContinuousOn hα).restrict
  let ι : S → closure S := inclusion subset_closure
  have hι : IsUniformInducing ι := (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hd : DenseRange ι := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  let v : closure S → ℝ := (hι.isDenseInducing hd).extend (fun x : S => f x)
  have hc : Continuous v := (uniformContinuous_uniformly_extend hι hd hu).continuous
  have hv (x : S) : v (ι x) = f x :=
    (hι.isDenseInducing hd).extend_eq_at hu.continuous.continuousAt
  let g (x : Vec d) := if hx : x ∈ closure S then v ⟨x, hx⟩ else 0
  have hg (x : closure S) : g x = v x := dite_eq_left x.2
  have hdist : Continuous (fun p : closure S × closure S => euclideanDist p.1.1 p.2.1) :=
    holderlocal_euclideanDist_continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hs : IsClosed {p : closure S × closure S | |v p.1 - v p.2| ≤ K * euclideanDist p.1.1 p.2.1 ^ α} :=
    isClosed_le ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs
      ((Real.continuous_rpow_const hα.le).comp hdist |>.const_mul K)
  have hall (p : closure S × closure S) : |v p.1 - v p.2| ≤ K * euclideanDist p.1.1 p.2.1 ^ α := by
    refine hs.closure_subset_iff.mpr ?_ ((hd.prodMap hd) p)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change |v (ι x) - v (ι y)| ≤ K * euclideanDist x.1 y.1 ^ α
    rw [hv x, hv y]
    exact hf _ x.2 _ y.2
  refine ⟨g, fun x hx => (hg (ι ⟨x, hx⟩)).trans (hv ⟨x, hx⟩), ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr (fun x => (hg x).symm)
  · intro x hx y hy
    rw [hg ⟨x, hx⟩, hg ⟨y, hy⟩]
    exact hall (⟨x, hx⟩, ⟨y, hy⟩)

end SpontaneousStochasticity.Holderlocal
