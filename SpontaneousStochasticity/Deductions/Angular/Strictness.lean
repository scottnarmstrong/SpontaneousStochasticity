module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NonconstantOnComponent
import SpontaneousStochasticity.Deductions.Angular.Buffer
import SpontaneousStochasticity.Deductions.Angular.Duality
import SpontaneousStochasticity.Deductions.Angular.RealCurrent
import SpontaneousStochasticity.DomConst.Connected
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.CurrentResults.Angular.Pairings
import SpontaneousStochasticity.Yaglom.Defect.Common
import SpontaneousStochasticity.Yaglom.Local.Sobolev
import Mathlib.Topology.Connected.LocallyConnected

/-! # Positive windows and constancy on connected components -/

public section

namespace SpontaneousStochasticity.Deductions.Angular

open CurrentResults CurrentResults.Angular Filter Homogenization MeasureTheory Set
  TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

private theorem window_dominates (χ ψ : 𝓓(G, ℝ)) (hχ : ∀ x, 0 ≤ χ x)
    (hψ : tsupport (⇑ψ) ⊆ {x | 0 < χ x}) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ x, ψ x ≤ t * χ x := by
  by_cases hn : (tsupport (⇑ψ)).Nonempty
  · obtain ⟨a, ha, hmin⟩ :=
      ψ.hasCompactSupport.exists_isMinOn hn χ.continuous.continuousOn
    obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have hc : 0 < χ a := hψ ha
    have hM₀ : 0 ≤ M := (norm_nonneg (ψ a)).trans (hM a)
    let t := M / χ a
    have ht : 0 ≤ t := div_nonneg hM₀ hc.le
    refine ⟨t, ht, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (⇑ψ)
    · calc
        ψ x ≤ M := (le_abs_self (ψ x)).trans (hM x)
        _ = t * χ a := (div_mul_cancel₀ _ hc.ne').symm
        _ ≤ t * χ x := mul_le_mul_of_nonneg_left (hmin hx) ht
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact mul_nonneg ht (hχ x)
  · refine ⟨0, le_rfl, fun x => ?_⟩
    rw [image_eq_zero_of_notMem_tsupport (fun hx => hn ⟨x, hx⟩), zero_mul]

private theorem windowGrad_sub (χ ψ : 𝓓(G, ℝ)) (u : Vec d → ℝ) (t : ℝ) :
    windowGrad (t • χ + (-1 : ℝ) • ψ) u =
      fun x i => t * windowGrad χ u x i - windowGrad ψ u x i := by
  funext x i
  have hc := χ.contDiff.differentiable (by simp) x
  have hp := ψ.contDiff.differentiable (by simp) x
  simp only [windowGrad, FunLike.coe_add, FunLike.coe_smul]
  rw [fderiv_add (hc.const_smul t) (hp.const_smul (-1)), fderiv_const_smul hc,
    fderiv_const_smul hp, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem image_scale {q : ℝ} {f : Vec d → ℝ} {V : Lp ℂ 2 (volume : Measure (EVec d))}
    (hV : Image q f V) (t : ℝ) : Image q (fun x => t * f x) (Complex.ofReal t • V) := by
  obtain ⟨b, hb, hB⟩ := hV
  refine ⟨Complex.ofReal t • b, ?_, by rw [map_smul, map_smul, hB, map_smul]⟩
  filter_upwards [Lp.coeFn_smul (Complex.ofReal t) b, hb] with x hs hx
  rw [hs, Pi.smul_apply, hx, smul_eq_mul, Complex.ofReal_mul]

/-- The two pairings in the local dissipation are linear in the window. -/
private theorem window_dissipation_linear (hd : 2 ≤ d)
    {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} {k : OmegaReg d γ} {L : Vec d → PathLaw d}
    (hcut : CutoffBounds γ L) (hG : Interfaces.Domain.isScalarGeneratorDomainSet G)
    {u v : ScalarL2 (G : Set (Vec d))} (hu : HasPathGeneratorValue L G u v)
    (hj : GraphCurrent γ (anchoredStream hg k) G u v) (χ ψ : 𝓓(G, ℝ)) (t : ℝ) :
    ∃ D E, IsLocalDissipation γ (anchoredStream hg k) u v χ D ∧
      IsLocalDissipation γ (anchoredStream hg k) u v ψ E ∧
      IsLocalDissipation γ (anchoredStream hg k) u v (t • χ + (-1 : ℝ) • ψ) (t * D - E) := by
  let K := tsupport (⇑χ) ∪ tsupport (⇑ψ)
  obtain ⟨η, hη⟩ := Domain.domain_exists_supported_cutoff G
    (χ.hasCompactSupport.union ψ.hasCompactSupport) (union_subset χ.tsupport_subset ψ.tsupport_subset)
  have hK : K ⊆ interior {x | η x = 1} := hη
  let q := 3 * γ / 4
  have hq₀ : γ / 2 < q := by dsimp [q]; linarith only [hg.1]
  have hq₁ : q < γ := by dsimp [q]; linarith only [hg.1]
  have hqpos : 0 ≤ q := (half_pos hg.1).le.trans hq₀.le
  obtain ⟨J, hJ, _⟩ := hj.2.1 η
  have hJq := hJ.1 q hq₀ hq₁
  obtain ⟨a, ha⟩ := localized_represents hJq
  obtain ⟨N, _, hN⟩ := cutoff_sobolev hcut hG hu η (s := q) (by linarith only [hq₁, hg.2])
  obtain ⟨b, hb, _⟩ := image_exists hN
  have image_grad (ω : 𝓓(G, ℝ)) (hω : tsupport (⇑ω) ⊆ K) :
      ∃ V : CurrentImage d, ∀ i, Image q (fun x => windowGrad ω (⇑u) x i) (V i) := by
    obtain ⟨M⟩ := window_exists hqpos (by linarith only [hq₁, hg.2]) (⇑ω)
      ω.contDiff (.inl ω.hasCompactSupport)
    refine ⟨fun i => M.D i b, fun i => ?_⟩
    have he (x : Vec d) : windowGrad ω (⇑u) x i =
        (η x * u x) * fderiv ℝ (⇑ω) x (basisVec i) := by
      by_cases hx : x ∈ tsupport (⇑ω)
      · rw [show η x = 1 from interior_subset (s := {x | η x = 1}) (hK (hω hx)), one_mul]
        rfl
      · rw [defect_windowGrad_zero ω (⇑u) hx, fderiv_of_notMem_tsupport ℝ hx, zero_apply, mul_zero]
        rfl
    simpa only [he] using M.grad i hb
  obtain ⟨V, hV⟩ := image_grad χ subset_union_left
  obtain ⟨W, hW⟩ := image_grad ψ subset_union_right
  let c := ∑ i, pair (a i) (V i)
  let e := ∑ i, pair (a i) (W i)
  have hpair (ω : 𝓓(G, ℝ)) (hω : tsupport (⇑ω) ⊆ K) {z : ℝ}
      (hz : DualValue (1 - q) a (windowGrad ω (⇑u)) z) :
      IsCurrentPair γ (anchoredStream hg k) u (tsupport (⇑ω)) (windowGrad ω (⇑u)) z :=
    localized_pair hg k hq₀ hq₁ hd hJq ha (hω.trans hK)
      (fun _ hx => defect_windowGrad_zero ω (⇑u) hx) hz
  let σ : 𝓓(G, ℝ) := t • χ + (-1 : ℝ) • ψ
  have hσ : tsupport (⇑σ) ⊆ K :=
    (tsupport_add _ _).trans (union_subset_union
      (tsupport_smul_subset_right (fun _ => t) (⇑χ))
      (tsupport_smul_subset_right (fun _ => (-1 : ℝ)) (⇑ψ)))
  have hcomb (i : Fin d) : Image (1 - (1 - q)) (fun x => windowGrad σ (⇑u) x i)
      (Complex.ofReal t • V i - W i) := by
    simp only [sub_sub_cancel, σ, windowGrad_sub]
    exact (image_scale (hV i) t).sub (hW i)
  have hlin : DualValue (1 - q) a (windowGrad σ (⇑u)) (t * c - e) := by
    have he : (∑ i, pair (a i) (Complex.ofReal t • V i - W i)) = t * c - e := by
      simp only [pair, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Finset.sum_sub_distrib,
        ← Finset.mul_sum, c, e]
    rw [← he]
    exact dual_of_images hcomb
  have hc : DualValue (1 - q) a (windowGrad χ (⇑u)) c :=
    dual_of_images (fun i => by simpa only [sub_sub_cancel] using hV i)
  have he : DualValue (1 - q) a (windowGrad ψ (⇑u)) e :=
    dual_of_images (fun i => by simpa only [sub_sub_cancel] using hW i)
  have hint : (∫ x in (G : Set (Vec d)), σ x * u x * v x) =
      t * (∫ x in (G : Set (Vec d)), χ x * u x * v x) -
        ∫ x in (G : Set (Vec d)), ψ x * u x * v x := by
    rw [← integral_const_mul, ← integral_sub ((defect_source_integrable χ u v).const_mul t)
      (defect_source_integrable ψ u v)]
    apply integral_congr_ae
    exact .of_forall fun x => by
      change (t * χ x + -1 * ψ x) * u x * v x = _
      ring
  refine ⟨_, _, ⟨defect_source_integrable χ u v, c, hpair χ subset_union_left hc, rfl⟩,
    ⟨defect_source_integrable ψ u v, e, hpair ψ subset_union_right he, rfl⟩,
    ⟨defect_source_integrable σ u v, t * c - e, hpair σ hσ hlin, ?_⟩⟩
  rw [hint]
  ring

/-- Theorem 12.3. Window domination and nonnegative dissipation imply
distributional rigidity on each connected component. -/
theorem positive_of_nonconstant (hd : 2 ≤ d)
    {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} {k : OmegaReg d γ}
    {L : Vec d → PathLaw d} (hcut : CutoffBounds γ L)
    (hG : Interfaces.Domain.isScalarGeneratorDomainSet G)
    {u v : ScalarL2 (G : Set (Vec d))} (hu : HasPathGeneratorValue L G u v)
    (hj : GraphCurrent γ (anchoredStream hg k) G u v)
    (hrigid : DissipationRigidity γ (anchoredStream hg k) G u v)
    (hDall : ∀ ω : 𝓓(G, ℝ), ∃ D, IsLocalDissipation γ (anchoredStream hg k) u v ω D ∧
      (∀ D', IsLocalDissipation γ (anchoredStream hg k) u v ω D' → D' = D) ∧
      ((∀ x, 0 ≤ ω x) → 0 ≤ D))
    (χ : 𝓓(G, ℝ)) (hχ : ∀ x, 0 ≤ χ x) {D : ℝ} (hD₀ : 0 ≤ D)
    (hunique : ∀ D', IsLocalDissipation γ (anchoredStream hg k) u v χ D' → D' = D)
    (hnc : NonconstantOnComponent u χ) : 0 < D := by
  by_contra! hD
  have hDzero : D = 0 := le_antisymm hD hD₀
  obtain ⟨x, hx, hnc⟩ := hnc
  have hopen : IsOpen {y | 0 < χ y} := isOpen_lt continuous_const χ.continuous
  let U : Opens (Vec d) := ⟨connectedComponentIn {y | 0 < χ y} x,
    hopen.connectedComponentIn⟩
  have hsub : (U : Set (Vec d)) ⊆ {y | 0 < χ y} := connectedComponentIn_subset _ _
  have hUG : U ≤ G := fun y hy =>
    χ.tsupport_subset (subset_tsupport _ (ne_of_gt (hsub hy)))
  apply hnc
  apply DomConst.domconst_ae_const_of_zero_distributional_gradient
    (U := U) (isConnected_connectedComponentIn_iff.mpr hx) (⇑u)
    (fun K _ hKU => (Lp.memLp u).mono_measure (Measure.restrict_mono (hKU.trans hUG) le_rfl))
  intro φ
  apply (hrigid U hUG ?_ φ).2
  intro ψ hψ hψ₀
  obtain ⟨t, _, hdom⟩ := window_dominates χ ψ hχ (hψ.trans hsub)
  let σ : 𝓓(G, ℝ) := t • χ + (-1 : ℝ) • ψ
  have hσ (y : Vec d) : 0 ≤ σ y := by
    change 0 ≤ t * χ y + -1 * ψ y
    linarith only [hdom y]
  obtain ⟨Dχ, Dψ, hDχ, hDψ, hdiff⟩ := window_dissipation_linear hd hcut hG hu hj χ ψ t
  obtain ⟨Eψ, _, hEψ, hp⟩ := hDall ψ
  obtain ⟨Eσ, _, hEσ, hs⟩ := hDall σ
  have hpos : 0 ≤ Dψ := (hEψ _ hDψ).symm ▸ hp hψ₀
  have hnonneg : 0 ≤ t * Dχ - Dψ := (hEσ _ hdiff).symm ▸ hs hσ
  rw [hunique _ hDχ, hDzero, mul_zero, zero_sub, neg_nonneg] at hnonneg
  exact le_antisymm hnonneg hpos ▸ hDψ

end SpontaneousStochasticity.Deductions.Angular
