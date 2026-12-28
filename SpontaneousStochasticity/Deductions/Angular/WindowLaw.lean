module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HasWeakDivergence
public import SpontaneousStochasticity.Statements.Defs.Yaglom.HolderExponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsLocalField
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NonconstantOnComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.NormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.OddNormalComponent
public import SpontaneousStochasticity.Statements.Defs.Yaglom.WindowBuffer
import SpontaneousStochasticity.Deductions.Angular.Buffer
import SpontaneousStochasticity.Deductions.Angular.Estimates
import SpontaneousStochasticity.Deductions.Angular.Locality
import SpontaneousStochasticity.Deductions.Angular.RealCurrent
import SpontaneousStochasticity.Deductions.Angular.Strictness

/-! # The angular law for a localized generator graph pair -/

public section

namespace SpontaneousStochasticity.Deductions.Angular

open CurrentResults Filter Homogenization Interfaces.Domain MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

local notation "E" => EVec d

private theorem angular_on_buffer (hAngular : angularFluxStmt) (hd : 2 ≤ d)
    {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} (k : OmegaReg d γ) {L : Vec d → PathLaw d}
    (hcut : CutoffBounds γ L) (hG : isScalarGeneratorDomainSet G)
    {u v : ScalarL2 (G : Set (Vec d))} (hu : HasPathGeneratorValue L G u v)
    (hj : GraphCurrent γ (anchoredStream hg k) G u v)
    (χ η : 𝓓(G, ℝ)) (r₀ : PosReal)
    (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (hη : ∀ x ∈ tsupport (⇑χ), ∀ y ∈ Metric.closedBall (0 : E) r₀.1,
      η (x + WithLp.ofLp y) = 1)
    {g W : WholeL2 d} (hga : (⇑g) =ᵐ[volume] fun x => -(η x * v x))
    (hW : (⇑W) =ᵐ[volume] fun x => η x * u x)
    {q : ℝ} (hq₀ : γ / 2 < q) (hq₁ : q < γ) :
    ∃ (C N : ℝ) (F : E → E) (B : E → ℝ), 0 ≤ C ∧ 0 ≤ N ∧
      IsLocalField γ (anchoredStream hg k) u v χ r₀ (F ∘ Subtype.val) (B ∘ Subtype.val) ∧
      AngularEstimate (1 - q) C N F B ∧ AngularIdentity F B := by
  obtain ⟨J, hJ, _⟩ := hj.2.1 η
  have hJq := hJ.1 q hq₀ hq₁
  obtain ⟨a, ha⟩ := localized_represents hJq
  have hsrc := localized_source hg k hq₀ hq₁ hd hj χ η hχη hJq ha hga
  have hs₀ : 1 / 2 < 1 - q := by linarith only [hq₁, hg.2]
  have hs₁ : 1 - q ≤ 1 := by linarith only [hq₀, hg.1]
  obtain ⟨N, hN, hscalar⟩ := cutoff_sobolev hcut hG hu η (sub_lt_sub_left hq₀ 1)
  let A := Real.sqrt (∑ i, ‖a i‖ ^ 2)
  obtain ⟨C, hC, hangular⟩ := hAngular d hd (1 - q) hs₀ hs₁ (⇑χ) χ.contDiff
    (.inl χ.hasCompactSupport) A ‖g‖ (Real.sqrt_nonneg _) (norm_nonneg _)
  obtain ⟨F, B, hFB, hest, hid⟩ :=
    hangular J a g ha le_rfl le_rfl hsrc W N (sobolev_congr hW.symm hscalar)
  exact ⟨C, N, F, B, hC, hN, local_fields hg k hq₀ hq₁ hd χ η r₀ hχη hη hJq ha hga hW hFB,
    hest, hid⟩

/-- The buffered application of Lemma 12.6 for every window and graph pair
gives the local law, including strictness, in Theorem 12.3. -/
theorem window_law (hAngular : angularFluxStmt) (hd : 2 ≤ d)
    {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32} (k : OmegaReg d γ) {L : Vec d → PathLaw d}
    (hgraph : GraphFacts γ (anchoredStream hg k) L) (hcut : CutoffBounds γ L)
    (hG : isScalarGeneratorDomainSet G) {u v : ScalarL2 (G : Set (Vec d))}
    (hu : HasPathGeneratorValue L G u v) (χ : 𝓓(G, ℝ)) (hχ : ∀ x, 0 ≤ χ x)
    (r₀ : PosReal) (hbuffer : WindowBuffer χ r₀) :
    ∃ (D : ℝ) (F : SepBall d r₀ → E) (B : SepBall d r₀ → ℝ),
      IsLocalDissipation γ (anchoredStream hg k) u v χ D ∧
      IsLocalField γ (anchoredStream hg k) u v χ r₀ F B ∧
      HasWeakDivergence F B ∧
      (∀ β : ℝ, 0 < β → β < 1 - γ → HolderExponent F β ∧ HolderExponent B β) ∧
      (let z : SepBall d r₀ := ⟨0, by simpa [SepBall] using r₀.2⟩
       F z = 0 ∧ B z = D ∧ 0 ≤ D) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : PosReal) (hr : r.1 < r₀.1),
        Integrable (normalComponent hr F) (directionMeasure d) ∧
        Integrable (oddNormalComponent hr F) (directionMeasure d) ∧
        |sphereMean (normalComponent hr F) - (r.1 / (d : ℝ)) * D| ≤
          C * Real.rpow r.1 (2 - γ - ε) ∧
        |sphereMean (oddNormalComponent hr F) + (4 * r.1 / (d : ℝ)) * D| ≤
          4 * C * Real.rpow r.1 (2 - γ - ε)) ∧
      (NonconstantOnComponent u χ → 0 < D) := by
  obtain ⟨_, hj, hrigid, hDall⟩ := hgraph G hG u v hu
  obtain ⟨D, hD, huniq, hD₀⟩ := hDall χ
  have hD₀ := hD₀ hχ
  obtain ⟨η, hχη, hη⟩ := exists_buffer_cutoff χ r₀ hbuffer
  obtain ⟨W, hW⟩ := whole_cutoff η u
  obtain ⟨vη, hvη⟩ := whole_cutoff η v
  let g : WholeL2 d := -vη
  have hgmem : (⇑g) =ᵐ[volume] fun x => -(η x * v x) := by
    have hn := Lp.coeFn_neg vη
    simp only [Measure.restrict_univ] at hn
    exact EventuallyEq.trans hn (hvη.mono fun _ hx => congrArg Neg.neg hx)
  have ex (p : ℝ) (hp₀ : γ / 2 < p) (hp₁ : p < γ) :=
    angular_on_buffer hAngular hd k hcut hG hu hj χ η r₀ hχη hη hgmem hW hp₀ hp₁
  obtain ⟨q, hq₀, hq₁⟩ := exists_between (show γ / 2 < γ by linarith only [hg.1])
  obtain ⟨_, _, F, B, _, _, hFB, _, hid⟩ := ex q hq₀ hq₁
  let z : SepBall d r₀ := ⟨0, by simpa [SepBall] using r₀.2⟩
  have hz := local_zero hFB z rfl
  have hB₀ : B 0 = D := huniq _ hz.2
  refine ⟨D, F ∘ Subtype.val, B ∘ Subtype.val, hD, hFB, restrict_divergence hid r₀, ?_,
    ⟨hz.1, hB₀, hD₀⟩, ?_, positive_of_nonconstant hd hcut hG hu hj hrigid hDall χ hχ hD₀ huniq⟩
  · intro β hβ hβγ
    obtain ⟨p, hp₀, hp₁⟩ := exists_between
      (show γ / 2 < min γ ((1 - β) / 2) by
        exact lt_min (by linarith only [hg.1]) (by linarith only [hβγ]))
    obtain ⟨C', N', F', B', hC', hN', hFB', hest', _⟩ := ex p hp₀ (hp₁.trans_le (min_le_left _ _))
    obtain ⟨hF, hB⟩ := local_fields_unique hFB' hFB
    rw [← hF, ← hB]
    exact restrict_holder hest' hC' hN' r₀ hβ
      (by have hp := hp₁.trans_le (min_le_right γ ((1 - β) / 2)); linarith only [hp])
  · intro ε hε
    let δ := min ε (γ / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hg.1)
    have hδε : δ ≤ ε := min_le_left _ _
    obtain ⟨p, hp₀, hp₁⟩ := exists_between
      (show γ / 2 < min γ ((γ + δ) / 2) by
        exact lt_min (by linarith only [hg.1]) (by linarith only [hδ]))
    have hpγ := hp₁.trans_le (min_le_left _ _)
    have hps : 1 / 2 < 1 - p := by linarith only [hpγ, hg.2]
    have hb : 2 - γ - ε ≤ 2 * (1 - p) := by
      have hp := hp₁.trans_le (min_le_right γ ((γ + δ) / 2))
      linarith only [hp, hδε]
    obtain ⟨C', N', F', B', hC', hN', hFB', hest', hid'⟩ := ex p hp₀ hpγ
    obtain ⟨hF, hB⟩ := local_fields_unique hFB' hFB
    have hB₀' : B' 0 = D := (congrFun hB z).trans hB₀
    rw [← hF]
    let m := C' * N' / (d : ℝ)
    let T := r₀.1 ^ (2 * (1 - p) - (2 - γ - ε))
    have hm : 0 ≤ m := by dsimp [m]; positivity
    refine ⟨m * T, mul_nonneg hm (Real.rpow_nonneg r₀.2.le _), fun r hr => ?_⟩
    obtain ⟨hn, ho, hen, heo⟩ := restrict_sphere hps hC' hN' hest' hid' r₀ r hr
    rw [hB₀'] at hen heo
    have hpow : r.1 ^ (2 * (1 - p)) ≤ T * Real.rpow r.1 (2 - γ - ε) :=
      radius_power r r₀ hr hb
    refine ⟨hn, ho, hen.trans ?_, heo.trans ?_⟩
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow hm
    · simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4 * m by positivity)

end SpontaneousStochasticity.Deductions.Angular
