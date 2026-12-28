module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalField
import SpontaneousStochasticity.Deductions.Angular.Duality
import SpontaneousStochasticity.Yaglom.Current.Pairing

/-! # The source equation and field identities on a buffered window -/

public section

namespace SpontaneousStochasticity.Deductions.Angular

open CurrentResults Filter Homogenization MeasureTheory Set TemperedDistribution TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ} {G : Opens (Vec d)}

local notation "E" => EVec d

private theorem cutoff_support_one {η : 𝓓(G, ℝ)} :
    interior {x | η x = 1} ⊆ tsupport (⇑η) := by
  intro x hx
  apply subset_tsupport _
  change η x ≠ 0
  rw [show η x = 1 from interior_subset (s := {x | η x = 1}) hx]
  exact one_ne_zero

theorem localized_source {γ q : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (hq₀ : γ / 2 < q) (hq₁ : q < γ) (hd : 2 ≤ d) {u v : ScalarL2 (G : Set (Vec d))}
    (hj : GraphCurrent γ (anchoredStream hg k) G u v) (χ η : 𝓓(G, ℝ))
    (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    {J : Fin d → 𝓢'(E, ℂ)}
    (hJ : Interfaces.Domain.isLocalizedDomainFlux q (anchoredStream hg k) (⇑u) η J)
    {a : CurrentImage d} (ha : RepresentsCurrent (1 - q) J a)
    {g : WholeL2 d} (hga : (⇑g) =ᵐ[volume] fun x => -(η x * v x)) :
    WindowSource (1 - q) a g (⇑χ) := by
  let U : Opens (Vec d) := ⟨interior {x | η x = 1}, isOpen_interior⟩
  have hUG : U ≤ G := cutoff_support_one.trans η.tsupport_subset
  refine ⟨U, hχη, fun φ => ?_⟩
  let φG : 𝓓(G, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUG⟩
  obtain ⟨z, hz⟩ := smooth_test_dual (q := q) (a := a) φG
  have hpair := localized_pair hg k hq₀ hq₁ hd hJ ha φ.tsupport_subset (fun x hx => by
    funext i
    change fderiv ℝ (⇑φ) x (basisVec i) = 0
    rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]) hz
  have hzval := isCurrentPair_unique_proof γ _ u _ φ.hasCompactSupport _ _ _
    hpair (hj.2.2 φG).2
  have hInt : Integrable (fun x => g x * φ x) := by
    have hgmem := Lp.memLp g
    simp only [Measure.restrict_univ] at hgmem
    have hφ : MemLp (⇑φ) 2 (volume : Measure (Vec d)) :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    exact hgmem.integrable_mul hφ
  have he : (∫ x, g x * φ x) = -(∫ x in (G : Set (Vec d)), v x * φ x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun h => hx (hUG (φ.tsupport_subset h))))), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hga] with x hx
    by_cases h : x ∈ tsupport (⇑φ)
    · rw [hx, show η x = 1 from interior_subset (s := {x | η x = 1}) (φ.tsupport_subset h),
        one_mul, neg_mul]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero, neg_zero]
  change z = -(∫ x in (G : Set (Vec d)), v x * φ x) at hzval
  rw [he, ← hzval]
  exact ⟨hInt, hz⟩

private theorem dual_congr {s : ℝ} {a : CurrentImage d} {ψ ψ' : Vec d → Vec d} {z : ℝ}
    (h : ψ =ᵐ[volume] ψ') (hz : DualValue s a ψ z) : DualValue s a ψ' z := by
  obtain ⟨b, B, hb, hB⟩ := hz
  have he := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp h
  exact ⟨b, B, fun i => ⟨EventuallyEq.trans (hb i).1
    (he.mono fun _ hx => congrArg (fun w : Vec d => Complex.ofReal (w i)) hx), (hb i).2⟩, hB⟩

private theorem shifted_rep {u : ScalarL2 (G : Set (Vec d))} {χ η : 𝓓(G, ℝ)}
    {r₀ : PosReal} {W : WholeL2 d} (hW : (⇑W) =ᵐ[volume] fun x => η x * u x)
    (hη : ∀ x ∈ tsupport (⇑χ), ∀ y ∈ Metric.closedBall (0 : E) r₀.1,
      η (x + WithLp.ofLp y) = 1) (y : E) (hy : y ∈ Metric.closedBall (0 : E) r₀.1) :
    ∀ᵐ x ∂volume, x ∈ tsupport (⇑χ) → W (x + WithLp.ofLp y) = u (x + WithLp.ofLp y) := by
  have he := (measurePreserving_add_right (volume : Measure (Vec d))
    (WithLp.ofLp y)).quasiMeasurePreserving.ae_eq_comp hW
  filter_upwards [he] with x hx hχ
  change W (x + WithLp.ofLp y) = η (x + WithLp.ofLp y) * u (x + WithLp.ofLp y) at hx
  rw [hx, hη x hχ y hy, one_mul]

/-- The buffered angular fields restrict to the intrinsic formulas on the
given separation ball. -/
theorem local_fields {γ q : ℝ} (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (hq₀ : γ / 2 < q) (hq₁ : q < γ) (hd : 2 ≤ d) {u v : ScalarL2 (G : Set (Vec d))}
    (χ η : 𝓓(G, ℝ)) (r₀ : PosReal)
    (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (hη : ∀ x ∈ tsupport (⇑χ), ∀ y ∈ Metric.closedBall (0 : E) r₀.1,
      η (x + WithLp.ofLp y) = 1)
    {J : Fin d → 𝓢'(E, ℂ)}
    (hJ : Interfaces.Domain.isLocalizedDomainFlux q (anchoredStream hg k) (⇑u) η J)
    {a : CurrentImage d} (ha : RepresentsCurrent (1 - q) J a)
    {g W : WholeL2 d} (hga : (⇑g) =ᵐ[volume] fun x => -(η x * v x))
    (hW : (⇑W) =ᵐ[volume] fun x => η x * u x)
    {F : E → E} {B : E → ℝ} (hF : AngularFields (1 - q) a g W (⇑χ) F B) :
    IsLocalField γ (anchoredStream hg k) u v χ r₀ (F ∘ Subtype.val) (B ∘ Subtype.val) := by
  intro y
  have hy := shifted_rep hW hη y.1 (Metric.ball_subset_closedBall y.2)
  have h₀ : ∀ᵐ x ∂volume, x ∈ tsupport (⇑χ) → W x = u x := by
    filter_upwards [hW] with x hx hχ
    rw [hx, show η x = 1 from interior_subset (s := {x | η x = 1}) (hχη hχ), one_mul]
  obtain ⟨hcomp, hin, z, hz, hB⟩ := hF y.1
  let f (x : Vec d) := u (x + WithLp.ofLp y.1)
  have hf : (fun x => χ x * g x * W (x + WithLp.ofLp y.1)) =ᵐ[volume]
      (fun x => -(χ x * f x * v x)) := by
    filter_upwards [hga, hy] with x hx hyx
    by_cases hχ : x ∈ tsupport (⇑χ)
    · rw [hx, hyx hχ, show η x = 1 from interior_subset (s := {x | η x = 1}) (hχη hχ),
        one_mul]
      dsimp only [f]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hχ]
  have hi : Integrable (fun x => χ x * f x * v x) := (hin.congr hf).neg.congr
    (.of_forall fun x => neg_neg _)
  refine ⟨fun i => ?_, hi.integrableOn, z, ?_, ?_⟩
  · apply localized_pair hg k hq₀ hq₁ hd hJ ha hχη
    · intro x hx
      funext j
      simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, ite_self, Pi.zero_apply]
    · apply dual_congr _ (hcomp i)
      filter_upwards [hy, h₀] with x hyx hx
      by_cases hχ : x ∈ tsupport (⇑χ)
      · simp only [increment, hyx hχ, hx hχ]
      · simp only [image_eq_zero_of_notMem_tsupport hχ, zero_mul, ite_self]
  · apply localized_pair hg k hq₀ hq₁ hd hJ ha hχη
    · intro x hx
      funext j
      simp [windowGrad, fderiv_of_notMem_tsupport ℝ hx]
    · apply dual_congr _ hz
      filter_upwards [hy] with x hx
      funext i
      change W (x + WithLp.ofLp y.1) * fderiv ℝ (⇑χ) x (basisVec i) =
        u (x + WithLp.ofLp y.1) * fderiv ℝ (⇑χ) x (basisVec i)
      by_cases hχ : x ∈ tsupport (⇑χ)
      · rw [hx hχ]
      · rw [fderiv_of_notMem_tsupport ℝ hχ, zero_apply, mul_zero, mul_zero]
  · change B y.1 = -(∫ x in (G : Set (Vec d)), χ x * f x * v x) - z
    rw [hB, integral_congr_ae hf, integral_neg,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (χ.tsupport_subset h)),
          zero_mul, zero_mul])]

/-- Any two local field realizations agree throughout their separation ball. -/
theorem local_fields_unique {γ : ℝ} {K : Vec d → Mat d} {u v : ScalarL2 (G : Set (Vec d))}
    {χ : 𝓓(G, ℝ)} {r₀ : PosReal} {F F' : SepBall d r₀ → E} {B B' : SepBall d r₀ → ℝ}
    (h : IsLocalField γ K u v χ r₀ F B) (h' : IsLocalField γ K u v χ r₀ F' B') :
    F = F' ∧ B = B' := by
  constructor
  · funext y
    apply PiLp.ext
    intro i
    exact isCurrentPair_unique_proof γ K u _ χ.hasCompactSupport _ _ _ ((h y).1 i) ((h' y).1 i)
  · funext y
    obtain ⟨_, _, a, ha, he⟩ := h y
    obtain ⟨_, _, a', ha', he'⟩ := h' y
    rw [he, he', isCurrentPair_unique_proof γ K u _ χ.hasCompactSupport _ _ _ ha ha']

theorem local_zero {γ : ℝ} {K : Vec d → Mat d} {u v : ScalarL2 (G : Set (Vec d))}
    {χ : 𝓓(G, ℝ)} {r₀ : PosReal} {F : SepBall d r₀ → E} {B : SepBall d r₀ → ℝ}
    (h : IsLocalField γ K u v χ r₀ F B) (z : SepBall d r₀) (hz : z.1 = 0) :
    F z = 0 ∧ IsLocalDissipation γ K u v χ (B z) := by
  obtain ⟨hF, hInt, a, ha, hB⟩ := h z
  dsimp only at hInt ha hB
  have hI : ∀ x : Vec d, increment (⇑u) z.1 x = 0 := by simp [increment, hz]
  constructor
  · apply PiLp.ext
    intro i
    obtain ⟨q, ζ, hq₀, hq₁, hζ, _, _, hb, _⟩ := hF i
    have htest : (fun x : Vec d => fun j : Fin d => if j = i then χ x * increment (⇑u) z.1 x else 0)
        = 0 := by funext x j; simp [hI]
    have hn : IsCurrentPair γ K u (tsupport (⇑χ)) (0 : Vec d → Vec d) 0 := by
      obtain ⟨w, D, _, _, hw, hD, _⟩ := hb
      refine ⟨q, ζ, hq₀, hq₁, hζ, fun _ _ => rfl, 0, ?_, rfl⟩
      refine ⟨w, D, 0, 0, hw, fun j => ⟨(hD j).1, ?_, ?_⟩, by simp⟩
      · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
        simpa only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero] using hx
      · let ι := Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
        change besselPotential E ℂ q (ι 0) = ι 0
        rw [map_zero, map_zero]
    exact isCurrentPair_unique_proof γ K u _ χ.hasCompactSupport _ _ _
      (htest ▸ hF i) hn
  · simpa only [IsLocalDissipation, hz, WithLp.ofLp_zero, add_zero] using
      (show IntegrableOn (fun x => χ x * u (x + WithLp.ofLp z.1) * v x) (G : Set (Vec d)) ∧
        ∃ a : ℝ, IsCurrentPair γ K u (tsupport (⇑χ))
          (windowGrad χ (fun x => u (x + WithLp.ofLp z.1))) a ∧
          B z = -(∫ x in (G : Set (Vec d)), χ x * u (x + WithLp.ofLp z.1) * v x) - a from
        ⟨hInt, a, ha, hB⟩)

end SpontaneousStochasticity.Deductions.Angular
