module

public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Estimate
public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Viscosity
import SpontaneousStochasticity.Dirmean.StationaryAverage
import SpontaneousStochasticity.Shell.SampleSpace

/-! # Stationary averages, old observables and conditional gradients -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

open Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

variable {m h : ℤ} {ν : Set.Ioi (0 : ℝ)} {a : Bool} {e : Vec d} {B : ℝ} {ψ : Vec d → ℝ}

def Realizes (G : ShellGradientL2 P) (g : Field d) : Prop :=
  ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume, (shellRealization G ω x).toVec = g ω x

lemma realizes_full : Realizes (full hP ν m a e) (gradient hP ν m a e) := by
  filter_upwards [ae_ae_shellRealization_congr hP
    (ae_stationaryFullGradient_apply e (correction hP ν m a e))] with ω hw
  filter_upwards [hw] with x hx
  rw [hx]
  rfl

noncomputable abbrev diff (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (a : Bool) (e : Vec d) : Field d := gradient hP ν (m+h) a e - gradient hP ν m a e

lemma realizes_diff : Realizes (delta hP ν m h a e) (diff hP ν m h a e) := by
  filter_upwards [ae_ae_shellRealization_congr hP (Lp.coeFn_sub
    (correction hP ν (m+h) a e) (correction hP ν m a e))] with ω hw
  filter_upwards [hw] with x hx
  rw [hx]
  simp only [diff, gradient, Interfaces.Common.blockGradientRealization, Pi.sub_apply,
    add_sub_add_left_eq_sub]
  rfl

lemma old_full (hstat : stationaryGradientsStmt) :
    AEStronglyMeasurable[Shell.lowerSigma m Set.univ] (⇑(full hP ν m a e)) P.toMeasure :=
  (((hstat d γ c P hP m ν a).2 e).2.2.2.1).congr
    (ae_stationaryFullGradient_apply e (correction hP ν m a e)).symm

private noncomputable def avg (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (ψ : Vec d → ℝ)
    (f : ShellSequence d → ℝ) (ω : ShellSequence d) :=
  ν.1 * (3 ^ d * volumeAverage (box d m) (fun x => ψ x * shellRealization f ω x))

private lemma product_eq {G K : ShellGradientL2 P} {g k : Field d}
    (hg : Realizes G g) (hk : Realizes K k) (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (ψ : Vec d → ℝ) :
    product m ν ψ g k =ᵐ[P.toMeasure] avg m ν ψ (fun ω => ⟪G ω,K ω⟫_ℝ) := by
  filter_upwards [hg,hk] with ω u v
  refine (bracket_congr (m := m) (ae_restrict_of_ae (Filter.EventuallyEq.symm u))
    (ae_restrict_of_ae (Filter.EventuallyEq.symm v)) ν.1 ψ).trans ?_
  simp only [avg, bracket, shellRealization, HilbertVec.inner_def]

/-- A stationary pair has the same expected weighted spatial product
as its probability-space inner product times viscosity. -/
lemma average (hP : ShellLaw d γ c P) {G K : ShellGradientL2 P} {g k : Field d}
    (hg : Realizes G g) (hk : Realizes K k) (ν : Set.Ioi (0 : ℝ)) (hp : Test m B ψ) :
    Integrable (product m ν ψ g k) P.toMeasure ∧
    (∫ ω, product m ν ψ g k ω ∂P.toMeasure) = ν.1 * ⟪G,K⟫_ℝ := by
  let : IsFiniteMeasure (volumeMeasureOn (box d m)) := finite_box d m
  have he := product_eq hg hk ν m ψ
  obtain ⟨hi,ha⟩ := Dirmean.dirichlet_stationary_weighted_average hP (box d m)
    ((Lp.stronglyMeasurable G).measurable.inner (𝕜 := ℝ) (Lp.stronglyMeasurable K).measurable)
    (L2.integrable_inner G K) hp.smooth.continuous.measurable hp.bound
  refine ⟨((hi.const_mul ((3 : ℝ)^d)).const_mul ν.1).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  unfold avg
  rw [integral_const_mul, integral_const_mul, ha, ← mul_assoc ((3 : ℝ)^d), hp.mass, one_mul, L2.inner_def]

private lemma shift_old (m : ℤ) :
    letI : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m Set.univ
    Measurable (fun p : ShellSequence d × Vec d => ShellField.translateSequence p.2 p.1) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m Set.univ
  change @Measurable _ _ _ (MeasurableSpace.comap _ MeasurableSpace.pi) _
  rw [measurable_comap_iff]
  apply Measurable.of_eval
  intro p
  let f (z : Vec d) (ω : ShellSequence d) := ω p.1 (p.2.1 + z)
  have hc (ω : ShellSequence d) : Continuous (fun z => f z ω) :=
    (ω p.1).contDiff_two.continuous.comp (continuous_const.add continuous_id)
  have hm (z : Vec d) : Measurable (f z) := by
    let e (ω : ShellSequence d) (q : Set.Iic m × (Set.univ : Set (Vec d))) := ω q.1 q.2
    have he : Measurable e := comap_measurable e
    exact (measurable_pi_apply (X := fun _ => Mat d) (p.1, ⟨p.2.1 + z, trivial⟩)).comp he
  exact (measurable_uncurry_of_continuous_of_measurable hc hm).comp measurable_swap

private lemma old_avg {f : ShellSequence d → ℝ}
    (hf : @Measurable _ _ (Shell.lowerSigma m Set.univ) _ f)
    (ν : Set.Ioi (0 : ℝ)) (hp : Test m B ψ) :
    @Measurable _ _ (Shell.lowerSigma m Set.univ) _ (avg m ν ψ f) := by
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m Set.univ
  have h : Measurable (fun p : ShellSequence d × Vec d =>
      ψ p.2 * shellRealization f p.1 p.2) :=
    (hp.smooth.continuous.measurable.comp measurable_snd).mul (hf.comp (shift_old m))
  let : IsFiniteMeasure (volumeMeasureOn (box d m)) := finite_box d m
  exact measurable_const.mul (measurable_const.mul (measurable_const.mul
    (h.stronglyMeasurable.integral_prod_right' (ν := volumeMeasureOn (box d m))).measurable))

/-- Averaging old gradients against a deterministic test still uses only old shells. -/
lemma old_product (hstat : stationaryGradientsStmt) (hP : ShellLaw d γ c P)
    (ν : Set.Ioi (0 : ℝ)) (hp : Test m B ψ) (a : Bool) (e f : Vec d) :
    AEStronglyMeasurable[Shell.lowerSigma m Set.univ]
      (product m ν ψ (gradient hP ν m false e) (gradient hP ν m a f)) P.toMeasure := by
  have hu := old_full (hP := hP) (m := m) (ν := ν) (a := false) (e := e) hstat
  have hv := old_full (hP := hP) (m := m) (ν := ν) (a := a) (e := f) hstat
  obtain ⟨F,hm,he⟩ := hu.inner (𝕜 := ℝ) hv
  refine ⟨avg m ν ψ F, (old_avg hm.measurable ν hp).stronglyMeasurable,
    (product_eq realizes_full realizes_full ν m ψ).trans ?_⟩
  filter_upwards [ae_ae_shellRealization_congr hP he] with ω hω
  unfold avg volumeAverage
  refine congrArg (fun x : ℝ => ν.1 * (3 ^ d * ((volume (box d m)).toReal⁻¹ * x))) ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hω] with x hx
  rw [hx]

private lemma origin (ω : ShellSequence d) : ShellField.translateSequence 0 ω = ω := by
  funext k
  apply ShellField.ext
  intro x
  simp only [ShellField.translateSequence_apply, ShellField.translate_apply, add_zero]

lemma conditional (b : Expansion hP) {w : ShellSequence d → Vec d → ℝ} {g F : Field d}
    (hm : b.MeanPair w g F) :
    ∃ G : ShellGradientL2 P, Realizes G g ∧ ∀ U : ShellGradientL2 P,
      AEStronglyMeasurable[Shell.lowerSigma b.m Set.univ] (⇑U) P.toMeasure →
      ⟪G,U⟫_ℝ = ⟪delta hP b.ν b.m b.h b.adj b.e,U⟫_ℝ := by
  obtain ⟨_,_,_,_,G,hg,rfl⟩ := hm
  let D := delta hP b.ν b.m b.h b.adj b.e
  have he : (fun ω => HilbertVec.ofVec (b.dw ω 0)) =ᵐ[P.toMeasure] ⇑D := by
    filter_upwards [Lp.coeFn_sub (correction hP b.ν (b.m+b.h) b.adj b.e)
      (correction hP b.ν b.m b.adj b.e)] with ω hω
    unfold Expansion.dw Expansion.dv Expansion.du gradient Interfaces.Common.blockGradientRealization
    simp only [Pi.sub_apply, shellRealization, origin, add_sub_add_left_eq_sub]
    exact hω.symm
  have hl := Shell.restrictionSigma_le_ambient (Set.Iic b.m) (Set.univ : Set (Vec d))
  have hd := (Lp.memLp D).condExpL2_ae_eq_condExp (𝕜 := ℝ) hl
  rw [Lp.toLp_coeFn] at hd
  have eq : G = (condExpL2 (HilbertVec d) ℝ hl D : ShellGradientL2 P) :=
    Lp.ext (hg.trans ((condExp_congr_ae he).trans hd.symm))
  refine ⟨G, Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => rfl, ?_⟩
  intro U hu
  rw [eq]
  exact inner_condExpL2_eq_inner_fun hl D U hu

end SpontaneousStochasticity.BlockExpansion.PairingExpansion
