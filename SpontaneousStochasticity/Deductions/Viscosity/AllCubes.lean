module

public import SpontaneousStochasticity.Deductions.Viscosity.Selection
public import SpontaneousStochasticity.Deductions.Viscosity.Loads
public import SpontaneousStochasticity.Deductions.Viscosity.Discount
public import SpontaneousStochasticity.Deductions.Viscosity.PathConvergence

/-! # The complete killed occupation characterization on every cube -/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open Filter Homogenization MarkovProcess MeasureTheory PathResults Resolvent Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology BoundedContinuousFunction Matrix.Norms.Elementwise

variable {d : ℕ} [NeZero d] {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)} {V : ℕ → Family d} {L : Family d}

omit [NeZero d] in
theorem extend_memLp (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    MemLp (Viscous.extendCubeDatum (openCube z r) f) ∞ (volume.restrict (openCube z r)) :=
  memLp_top_of_bound (Viscous.measurable_extendCubeDatum z r f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall (Viscous.abs_extendCubeDatum_le_norm z r f))

/-- Step 5 of Proposition 7.8 at positive discount. -/
theorem positive_identity (hd : 2 ≤ d) (hL : Selected (hg := hg) (j := j) ν V L)
    (z : Vec d) (r : ℝ) (hr : 0 < r) (a : ℝ) (ha : 0 < a) (f : openCube z r →ᵇ ℝ) :
    ∃ w, represents (openCube z r) ν a (anchoredStream hg j)
        (Viscous.extendCubeDatum (openCube z r) f) w ∧
      ∀ x ∈ openCube z r, w x = ∫ p, Viscous.cubeOccupation (openCube z r) a f p ∂(L x).toMeasure := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  let O : Opens (Vec d) := ⟨Q, hQ.isOpen⟩
  let g := Viscous.extendCubeDatum Q f
  have hgLp := extend_memLp z r f
  obtain ⟨w, hw⟩ := exists_rep hd hr (streamBound hQ hg j) (skew Q) ν ha.le hgLp
  obtain ⟨F, hbound, hlim⟩ := smooth_load z r f O rfl
  have hrep (n : ℕ) := hL.2.2.1 O ⟨z,r,hr,rfl⟩ a ha (F n)
  choose v hv he using hrep
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  let f₂ := hgLp.mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
  let F₂ (n : ℕ) := (test_memLp (F n)).mono_exponent (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
  let A (n : ℕ) : ScalarL2 Q := (F₂ n).toLp (F n)
  let b : ScalarL2 Q := f₂.toLp g
  have hA (n : ℕ) : ⇑(A n) =ᵐ[volume.restrict Q] F n := (F₂ n).coeFn_toLp
  have hb : ⇑b =ᵐ[volume.restrict Q] g := f₂.coeFn_toLp
  have hAf (n : ℕ) : MemLp (A n) ∞ (volume.restrict Q) := (test_memLp (F n)).ae_eq (hA n).symm
  have hAb (n : ℕ) : eLpNorm (A n) ∞ (volume.restrict Q) ≤ ENNReal.ofReal (‖f‖ + 1) := by
    rw [eLpNorm_congr_ae (hA n)]
    simpa using eLpNorm_le_of_ae_bound (p := ∞)
      (μ := volume.restrict Q) (F n).continuous.aestronglyMeasurable
      (Eventually.of_forall (hbound n))
  have ht := load_tendsto hQ F₂ f₂ hbound hlim
  have hconv := positive_convergence (ν := ν) (hg := hg) (j := j) hd hr ha
    ENNReal.ofReal_lt_top hAf hAb hA hb hv hw ht
  refine ⟨w, hw, fun x hx => ?_⟩
  have hpath := positive_occupation_limit (μ := (L x).toMeasure) hQ.isOpen ha
    (fun n => (F n).continuous.measurable)
    (B := ‖f‖ + 1) (by positivity) hbound hlim
  have ht' := hconv.tendsto_at (subset_closure hx)
  exact tendsto_nhds_unique ht' (hpath.congr (fun n => (he n (subset_closure hx)).symm))

private noncomputable def discounts (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem discounts_pos (n : ℕ) : 0 < discounts n := by unfold discounts; positivity

private theorem discounts_tendsto : Tendsto discounts atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private theorem discounts_anti : Antitone discounts := by
  intro m n hmn
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

private theorem discount_reps (hd : 2 ≤ d) (hL : Selected (hg := hg) (j := j) ν V L)
    (z : Vec d) (r : ℝ) (hr : 0 < r) (f : openCube z r →ᵇ ℝ) :
    ∃ (w : Vec d → ℝ) (v : ℕ → Vec d → ℝ),
      represents (openCube z r) ν 0 (anchoredStream hg j) (Viscous.extendCubeDatum _ f) w ∧
      (∀ n x, x ∈ openCube z r → v n x =
        ∫ p, Viscous.cubeOccupation (openCube z r) (discounts n) f p ∂(L x).toMeasure) ∧
      TendstoUniformlyOn v w atTop (closure (openCube z r)) := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  have hf := extend_memLp z r f
  obtain ⟨w, hw⟩ := exists_rep hd hr (streamBound hQ hg j) (skew Q) ν le_rfl hf
  obtain ⟨b, hb⟩ := loadClass hQ hf
  have hpos (n : ℕ) := positive_identity hd hL z r hr (discounts n) (discounts_pos n) f
  choose v hv he using hpos
  refine ⟨w, v, hw, he, ?_⟩
  exact zero_discount (ν := ν) (hg := hg) (j := j) hd hr discounts_pos discounts_tendsto
    (hf.ae_eq hb.symm) hb hv hw

/-- The undiscounted lifetime is integrable, by monotone convergence with
the positive discounted occupations of the unit load. -/
theorem finite_mean (hd : 2 ≤ d) (hL : Selected (hg := hg) (j := j) ν V L)
    (z : Vec d) (r : ℝ) (hr : 0 < r) (x : Vec d) (hx : x ∈ openCube z r) :
    (∫⁻ p, ContinuousPath.exitTime (openCube z r) p ∂(L x).toMeasure) < ⊤ := by
  let Q := openCube z r
  let f : Q →ᵇ ℝ := 1
  obtain ⟨w, v, -, he, ht⟩ := discount_reps hd hL z r hr f
  have hu (n : ℕ) : v n x =
      ∫ p, Viscous.occupationIntegral Q (discounts n) (fun _ => 1) p ∂(L x).toMeasure := by
    rw [he n x hx]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    unfold Viscous.occupationIntegral
    apply setIntegral_congr_fun (measurableSet_Ici.inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
    intro t ht
    have hh := ContinuousPath.mem_of_lt_exitTime Q p t.toNNReal ht.2
    change Real.exp (-discounts n * t) * Viscous.extendCubeDatum Q f (p t.toNNReal) =
      Real.exp (-discounts n * t) * 1
    rw [Viscous.extendCubeDatum_apply, dite_eq_left hh]
    rfl
  rw [mean_exit (L x).toMeasure (killed_openCube_domain z r).isOpen
    discounts_pos discounts_anti discounts_tendsto hu (ht.tendsto_at (subset_closure hx))]
  exact ENNReal.ofReal_lt_top

/-- The occupation formula at discount zero, after proving finite mean exit. -/
theorem zero_identity (hd : 2 ≤ d) (hL : Selected (hg := hg) (j := j) ν V L)
    (z : Vec d) (r : ℝ) (hr : 0 < r) (f : openCube z r →ᵇ ℝ) :
    ∃ w, represents (openCube z r) ν 0 (anchoredStream hg j) (Viscous.extendCubeDatum _ f) w ∧
      ∀ x ∈ openCube z r, w x = ∫ p, Viscous.cubeOccupation (openCube z r) 0 f p ∂(L x).toMeasure := by
  obtain ⟨w, v, hw, he, ht⟩ := discount_reps hd hL z r hr f
  refine ⟨w, hw, fun x hx => ?_⟩
  have hlim := zero_occupation_limit (killed_openCube_domain z r).isOpen
    (finite_mean hd hL z r hr x hx) (fun n => (discounts_pos n).le) discounts_tendsto
    (Viscous.measurable_extendCubeDatum z r f) (Viscous.abs_extendCubeDatum_le_norm z r f)
  exact tendsto_nhds_unique (ht.tendsto_at (subset_closure hx)) (hlim.congr (fun n => (he n x hx).symm))

/-- Proposition 7.8(b), including the characterization at discount zero. -/
theorem all_cubes (hd : 2 ≤ d) (hL : Selected (hg := hg) (j := j) ν V L) :
    IsViscousPathFamily hg j ν L := by
  refine ⟨?_, fun z r hr => ⟨finite_mean hd hL z r hr, ?_⟩⟩
  · obtain ⟨K, hK, -⟩ := hL.1
    exact ⟨K,hK⟩
  intro a ha f
  have h : ∃ w, represents (openCube z r) ν a (anchoredStream hg j)
      (Viscous.extendCubeDatum (openCube z r) f) w ∧
      ∀ x ∈ openCube z r, w x = ∫ p, Viscous.cubeOccupation (openCube z r) a f p ∂(L x).toMeasure := by
    rcases eq_or_lt_of_le ha with he | hp
    · subst a
      exact zero_identity hd hL z r hr f
    · exact positive_identity hd hL z r hr a hp f
  obtain ⟨w, hw, hocc⟩ := h
  obtain ⟨hc, hz, u, hue, huw⟩ := hw
  refine ⟨u, ⟨w ∘ Subtype.val, hc.comp continuous_subtype_val⟩, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => hz x hx
  · filter_upwards [hue] with x hx hxc
    exact hx
  · simpa only [Viscous.extendCubeDatum_apply] using huw
  · intro x hx
    change w x = _
    simpa only [Viscous.cubeOccupation, Viscous.occupationIntegral, Viscous.extendCubeDatum_apply]
      using hocc x hx

end SpontaneousStochasticity.Deductions.Viscosity
