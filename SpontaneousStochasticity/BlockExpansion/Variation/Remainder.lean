module

public import SpontaneousStochasticity.BlockExpansion.Variation.Data

/-! # Energy and mollification of the remainder with frozen slope -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable {β W L B U S T : ℝ} {ζ : Vec d → ℝ} {b : Expansion hP}

/-- The three bounds from the linearization needed after the slope is frozen. -/
structure LinearBounds (b : Expansion hP) (ζ : Vec d → ℝ) (T : ℝ) : Prop where
  slope : Bound P 64 T (fun ω => ‖b.q ω‖ₑ)
  error : ∀ x, Moment P 12 (T * Real.sqrt γ)
    (fun ω => smooth ζ b.m (b.dw ω) x - shellRealization b.q ω x)
  shift : ∀ x ∈ b.Q 4, Moment P 24 (T * Real.sqrt γ)
    (fun ω => shellRealization b.q ω x - b.q ω)

theorem coord_le (q : HilbertVec d) (i : Fin d) : ‖q.toVec i‖ₑ ≤ ‖q‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_le_pi_norm q.toVec i).trans (HilbertVec.norm_toVec_le_norm q))

private theorem energy_sub (ν s : ℝ) (V : Set (Vec d)) (f g : Vec d → Vec d) :
    energy ν s V (f - g) ≤ energy ν s V f + energy ν s V g := by
  have he : HilbertVec.ofVec ∘ (f-g) = HilbertVec.ofVec ∘ f - HilbertVec.ofVec ∘ g :=
    funext fun _ => (HilbertVec.ofVecL d).map_sub _ _
  unfold energy spatialL2
  rw [he, ← mul_add]
  exact mul_le_mul_right (eLpNorm_sub_le (by norm_num)) _

private theorem energy_sum (ν s : ℝ) (V : Set (Vec d)) (q : HilbertVec d)
    (g : Fin d → Vec d → Vec d) :
    energy ν s V (fun y => ∑ i, q.toVec i • g i y) ≤ ∑ i, ‖q‖ₑ * energy ν s V (g i) := by
  have he : HilbertVec.ofVec ∘ (fun y => ∑ i, q.toVec i • g i y) =
      ∑ i, q.toVec i • (HilbertVec.ofVec ∘ g i) := by
    funext y
    rw [Finset.sum_apply]
    change HilbertVec.ofVecL d (∑ i, q.toVec i • g i y) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (HilbertVec.ofVecL d).map_smul _ _
  unfold energy spatialL2
  rw [he]
  refine (mul_le_mul_right (eLpNorm_sum_le (by norm_num)) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm ‖q‖ₑ]
  exact mul_le_mul_right (eLpNorm_const_smul_le.trans (mul_le_mul_left (coord_le q i) _)) _

theorem remainder_energy_le (b : Expansion hP) (β : ℝ) (ω : ShellSequence d) :
    energy b.ν b.s (b.Q 5) (b.remainderGrad ω) ≤
      (initial b β b.v b.dv ω + initial b β b.u b.du ω) +
        ∑ i, ‖b.q ω‖ₑ * initial b β (b.basis i) (axis b i) ω := by
  refine (energy_sub _ _ _ (b.dv ω - b.du ω)
    (fun y => ∑ i, (b.q ω).toVec i • axis b i ω y)).trans (add_le_add ?_ ?_)
  · exact (energy_sub _ _ _ _ _).trans (add_le_add le_self_add le_self_add)
  · exact (energy_sum _ _ _ (b.q ω) (fun i => axis b i ω)).trans
      (Finset.sum_le_sum fun _ _ => mul_le_mul_right le_self_add _)

noncomputable abbrev energyCost (d : ℕ) (B T : ℝ) := B + B + d * (T * B)

theorem energy_bound (h : Data b β ζ W L B U S) (ht : LinearBounds b ζ T) :
    Bound P 16 (energyCost d B T) (fun ω => energy b.ν b.s (b.Q 5) (b.remainderGrad ω)) := by
  have hi := (h.top.add h.old (by norm_num)).lower (by norm_num : (16 : ℝ) ≤ 32)
  have hq := ht.slope.lower (by norm_num : (32 : ℝ) ≤ 64)
  have hs := Bound.sum Finset.univ
    (fun i ω => ‖b.q ω‖ₑ * initial b β (b.basis i) (axis b i) ω)
    (fun i => hq.mul (h.axes i) (by norm_num [Real.holderTriple_iff] :
      (32 : ℝ).HolderTriple 32 16)) (by norm_num)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  exact (hi.add hs (by norm_num)).mono
    (measurable_energy _ _ _ (measurable_remainderGrad b)).aemeasurable
    (.of_forall (remainder_energy_le b β))

noncomputable abbrev smoothCost (d : ℕ) (U T : ℝ) := T + T + d * (T * U)

theorem smooth_bound (h : Data b β ζ W L B U S) (ht : LinearBounds b ζ T)
    (hζ : IsKernel ζ) (hT : 0 < T) (hU : 0 < U) :
    Bound P 12 (smoothCost d U T * Real.sqrt γ)
      (fun ω => spatialL2 (b.Q 4) (smooth ζ b.m (b.remainderGrad ω))) := by
  have hm := measurable_smooth (m := b.m) hζ (measurable_remainderGrad b)
  refine spatial_moment (g := fun ω => smooth ζ b.m (b.remainderGrad ω))
    _ (by unfold smoothCost; positivity) hm ?_
  intro x hx
  let Z := fun i ω => smooth ζ b.m (axis b i ω) x - HilbertVec.ofVec (basisVec i)
  have hq := ht.slope.lower (by norm_num : (24 : ℝ) ≤ 64)
  have hs := Bound.sum Finset.univ (fun i ω => ‖b.q ω‖ₑ * ‖Z i ω‖ₑ)
    (fun i => hq.mul (enormBound (by positivity) (h.smooth_axis i x))
      (by norm_num [Real.holderTriple_iff] : (24 : ℝ).HolderTriple 24 12)) (by norm_num)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have he := (enormBound (by positivity) (ht.error x)).add
    ((enormBound (by positivity) (ht.shift x hx)).lower (by norm_num : (12 : ℝ) ≤ 24))
    (by norm_num)
  have hh := (he.add hs (by norm_num)).raise
    (show _ ≤ smoothCost d U T * Real.sqrt γ from le_of_eq (by unfold smoothCost; ring))
  refine hh.dominate (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [smooth_remainder b hζ hx h.equation] with ω hw
  rw [hw]
  refine enorm_sub_le.trans (add_le_add (enorm_add_le _ _) ?_)
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← ofReal_norm, norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  exact mul_le_mul_left (coord_le _ _) _

noncomputable abbrev remainderCost (d : ℕ) (W L B U T : ℝ) :=
  L * (smoothCost d U T + defectCost L * energyCost d B T + W)

/-- The defect only needs an order sixteen energy bound. Multiplication by
the local regularity constant then leaves eight moments for the interior size. -/
theorem remainder_bound (h : Data b β ζ W L B U S) (ht : LinearBounds b ζ T)
    (hζ : IsKernel ζ) (hT : 0 < T) (hU : 0 < U) (hL : 0 < L) :
    Moment P 8 (remainderCost d W L B U T * Real.sqrt γ) (rSize b β) := by
  obtain ⟨M,D,h0,hM,hD,he⟩ := h.estimates
  have hs := smooth_bound h ht hζ hT hU
  have hd := (enormBound (by unfold defectCost; positivity) hD).mul (energy_bound h ht)
    (by norm_num [Real.holderTriple_iff] : (48 : ℝ).HolderTriple 16 12)
  have ha := (hs.add hd (by norm_num)).add (h.load.lower (by norm_num)) (by norm_num)
  have hm := (enormBound hL.le hM).lower (by norm_num : (24 : ℝ) ≤ 64)
  have hh := (hm.mul ha (by norm_num [Real.holderTriple_iff] :
    (24 : ℝ).HolderTriple 12 8)).raise
      (show _ ≤ remainderCost d W L B U T * Real.sqrt γ from
        le_of_eq (by unfold remainderCost; ring))
  refine (hh.mono (measurable_size b β) ?_).le
  filter_upwards [he, h.load.finite (by norm_num), continuous_load b, continuous_remainder b,
    remainder_solves b h.equation] with ω hl hf hc hr hw
  rw [Real.enorm_eq_ofReal (zero_le_one.trans (h0 ω).1), Real.enorm_eq_ofReal (h0 ω).2]
  exact interior_le b h.beta hc hf hr hw hl

end SpontaneousStochasticity.BlockExpansion.Variation
