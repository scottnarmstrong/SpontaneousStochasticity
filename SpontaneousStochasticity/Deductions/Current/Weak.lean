module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
public import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import SpontaneousStochasticity.Flux.WeakCompactness
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Weak convergence of zero extensions in Bessel potential coordinates -/

public section

namespace SpontaneousStochasticity.Deductions.Current

open Algsuperdiff.Section4.Provider.ExcessDecay CurrentResults CurrentOperatorLimit
open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace
open scoped ENNReal SchwartzMap Topology InnerProductSpace

variable {d : ℕ} {Q : Opens (Vec d)}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "T" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

private theorem weak_extension {v : ℕ → ScalarL2 (Q : Set (Vec d))}
    {u : ScalarL2 (Q : Set (Vec d))}
    (hw : ∀ f, Tendsto (fun n => inner ℝ f (v n)) atTop (𝓝 (inner ℝ f u)))
    (F : H →L[ℝ] ℝ) :
    Tendsto (fun n => F (oplimitZeroExtendL2 Q.isOpen.measurableSet (v n))) atTop
      (𝓝 (F (oplimitZeroExtendL2 Q.isOpen.measurableSet u))) := by
  let hQ := Q.isOpen.measurableSet
  let Z := oplimitZeroExtendL2 hQ
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let A : ScalarL2 (Q : Set (Vec d)) →L[ℝ] H := {
    toFun := Z
    map_add' := by
      intro f g
      apply Lp.ext
      have ha := (ae_eq_restrict_iff_indicator_ae_eq hQ).mp (Lp.coeFn_add f g)
      filter_upwards [oplimitZeroExtendL2_ae hQ (f + g), oplimitZeroExtendL2_ae hQ f,
        oplimitZeroExtendL2_ae hQ g, Lp.coeFn_add (Z f) (Z g),
        he.quasiMeasurePreserving.ae_eq_comp ha] with x hx hf hg hsum hfg
      change Z (f + g) x = (Z f + Z g) x
      rw [hsum, Pi.add_apply, hx, hf, hg]
      change (Q : Set (Vec d)).indicator (⇑(f + g)) (WithLp.ofLp x) =
        (Q : Set (Vec d)).indicator (fun y => f y + g y) (WithLp.ofLp x) at hfg
      by_cases hxQ : WithLp.ofLp x ∈ (Q : Set (Vec d))
      · simp only [zeroExtend, hfg, Set.indicator_of_mem hxQ, Complex.ofReal_add]
      · simp [zeroExtend, hxQ]
    map_smul' := by
      intro c f
      apply Lp.ext
      have ha := (ae_eq_restrict_iff_indicator_ae_eq hQ).mp (Lp.coeFn_smul c f)
      filter_upwards [oplimitZeroExtendL2_ae hQ (c • f), oplimitZeroExtendL2_ae hQ f,
        Lp.coeFn_smul c (Z f), he.quasiMeasurePreserving.ae_eq_comp ha] with x hx hf hsm hcf
      change Z (c • f) x = (c • Z f) x
      rw [hsm, Pi.smul_apply, hx, hf]
      change (Q : Set (Vec d)).indicator (⇑(c • f)) (WithLp.ofLp x) =
        (Q : Set (Vec d)).indicator (fun y => c • f y) (WithLp.ofLp x) at hcf
      by_cases hxQ : WithLp.ofLp x ∈ (Q : Set (Vec d))
      · simp only [zeroExtend, hcf, Set.indicator_of_mem hxQ, Complex.real_smul, smul_eq_mul,
          Complex.ofReal_mul]
      · simp [zeroExtend, hxQ]
    cont := (isometry_oplimitZeroExtendL2 hQ).continuous }
  obtain ⟨f, hf⟩ := (InnerProductSpace.toDual ℝ (ScalarL2 (Q : Set (Vec d)))).surjective (F.comp A)
  have h := hw f
  simp_rw [← InnerProductSpace.toDual_apply_apply, hf] at h
  exact h

/-- Uniform Hˢ bounds and weak L² convergence give weak Hˢ convergence.
Every weak cluster point of the Bessel potentials agrees on Schwartz tests. -/
theorem weak_sobolev {v : ℕ → DirichletTrial Q} {u : ScalarL2 (Q : Set (Vec d))}
    {s C : ℝ} (hw : ∀ f, Tendsto (fun n => inner ℝ f (potential (v n))) atTop (𝓝 (inner ℝ f u)))
    (hb : ∀ᶠ n in atTop, HasSobolevNormLE s (extendedPotential (v n)) C) :
    ∃ (V : H) (z : ℕ → H),
      besselPotential E ℂ s (T (oplimitZeroExtendL2 Q.isOpen.measurableSet u)) = T V ∧
      (∀ᶠ n in atTop, besselPotential E ℂ s
        (T (oplimitZeroExtendL2 Q.isOpen.measurableSet (potential (v n)))) = T (z n)) ∧
      ∀ F : H →L[ℝ] ℝ, Tendsto (fun n => F (z n)) atTop (𝓝 (F V)) := by
  classical
  let hQ := Q.isOpen.measurableSet
  let Z := oplimitZeroExtendL2 hQ
  let B := besselPotential E ℂ s
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have hex (n : ℕ) : ∃ z : H, ‖z‖ ≤ C ∧
      B (T (Z (potential (v (max n N))))) = T z := by
    obtain ⟨a, z, ha, hz, hc⟩ := hN _ (le_max_right n N)
    have he : a = Z (potential (v (max n N))) :=
      Lp.ext (EventuallyEq.trans ha (EventuallyEq.symm (oplimitZeroExtendL2_ae hQ (potential (v (max n N))))))
    subst a
    exact ⟨z, hc, hz⟩
  choose z hz he using hex
  have he' : ∀ᶠ n in atTop, B (T (Z (potential (v n)))) = T (z n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [max_eq_left hn] using he n
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have sub (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
      ∃ V : H, B (T (Z u)) = T V ∧ ∃ b : ℕ → ℕ, StrictMono b ∧
        ∀ F : H →L[ℝ] ℝ, Tendsto (fun n => F (z (a (b n)))) atTop (𝓝 (F V)) := by
    obtain ⟨V, b, h, hweak⟩ := Flux.exists_flux_weaklyConvergent_subsequence (z ∘ a) C (fun n => hz _)
    refine ⟨V, ?_, b, h, hweak⟩
    ext ψ
    let ev : 𝓢'(E, ℂ) →L[ℂ] ℂ := PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ
    have eq (P : ℂ →L[ℝ] ℝ) : P (ev (B (T (Z u)))) = P (ev (T V)) := by
      have h₁ := (weak_extension hw (P.comp ((ev.comp (B.comp T)).restrictScalars ℝ))).comp
        (ha.comp h.tendsto_atTop)
      apply tendsto_nhds_unique _ (hweak (P.comp ((ev.comp T).restrictScalars ℝ)))
      apply h₁.congr'
      filter_upwards [(ha.comp h.tendsto_atTop).eventually he'] with n hn
      exact congrArg (P ∘ ev) hn
    exact Complex.ext (eq Complex.reCLM) (eq Complex.imCLM)
  obtain ⟨V, hV, _⟩ := sub id tendsto_id
  refine ⟨V, z, hV, he', fun F => tendsto_of_subseq_tendsto fun a ha => ?_⟩
  obtain ⟨W, hW, b, _, hweak⟩ := sub a ha
  have hinj : Function.Injective (T).toLinearMap :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  have heq := hinj (hW.symm.trans hV)
  subst W
  exact ⟨b, hweak F⟩

end SpontaneousStochasticity.Deductions.Current
