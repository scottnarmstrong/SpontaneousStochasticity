module

public import SpontaneousStochasticity.Resolvent.Killed.Iterated
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Bounded loads for iterated resolvents

The inner resolutions and multiplications bound the outermost load by the
product of the essential-supremum norms and inner reciprocal discounts.
-/

public section

namespace SpontaneousStochasticity.Closed

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set
open ZeroTraceSobolev
open scoped ENNReal

/-- An essential bound on a load propagates through one resolvent, with the
reciprocal discount as the bound on its norm. -/
theorem closed_boundedResolvent_ae_abs_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    {D : ℝ} (hD : 0 ≤ D) (hf : ∀ᵐ x ∂volume.restrict (openCube z r), |f.1 x| ≤ D) :
    ∀ᵐ x ∂volume.restrict (openCube z r),
      |(killedBoundedResolvent hg j z r nu lam f).1 x| ≤ (lam : ℝ)⁻¹ * D := by
  obtain ⟨u, hclass, hu⟩ :=
    killedResolvent_exists_weak_lift hg j z r nu.property lam.property.le f.1
  change ∀ᵐ x ∂volume.restrict (openCube z r),
    |toL2 (killedResolvent hg j z r nu.property lam.property.le f.1) x| ≤ _
  rw [← hclass, toL2_ofH10Function]
  filter_upwards [u.toH1Function.coeFn_toScalarL2, killedWeak_abs_le (killed_openCube_domain z r)
    nu.property lam.property (Filter.Eventually.of_forall (killed_anchoredStream_skew hg j))
    u hu hD hf] with x hx h
  rwa [hx]

/-- The real-valued essential supremum of a bounded load controls it almost
everywhere. -/
theorem closed_load_ae_abs_le {d : ℕ} {Q : Set (Vec d)} (f : KilledBoundedLoad Q) :
    ∀ᵐ x ∂volume.restrict Q, |f.1 x| ≤ (eLpNorm f.1 ∞ (volume.restrict Q)).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f.1) (μ := volume.restrict Q)] with x hx
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono f.2.eLpNorm_ne_top (by rwa [eLpNorm_exponent_top f.2.aestronglyMeasurable])

/-- The class of the outermost load has the deterministic essential bound
used in the Hölder estimate, even when the inner iterates depend on the sample. -/
theorem closed_iteratedLoad_ae_abs_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    let Q := openCube z r
    let B (g : KilledBoundedLoad Q) := (eLpNorm g.1 ∞ (volume.restrict Q)).toReal
    ∀ᵐ x ∂volume.restrict Q, |(killedIteratedLoad hg j z r nu f tail).1 x| ≤
      B f * (tail.map fun p => B p.2 / (p.1 : ℝ)).prod := by
  intro Q B
  have hB (g : KilledBoundedLoad Q) : 0 ≤ B g := ENNReal.toReal_nonneg
  induction tail generalizing f with
  | nil =>
    simpa only [killedIteratedLoad, List.map_nil, List.prod_nil, mul_one] using closed_load_ae_abs_le f
  | cons p tail ih =>
    let g := killedIteratedLoad hg j z r nu p.2 tail
    let v := killedBoundedResolvent hg j z r nu p.1 g
    let T := (tail.map fun p => B p.2 / (p.1 : ℝ)).prod
    have hT : 0 ≤ T := List.prod_nonneg (by
      intro c hc
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hc
      exact div_nonneg (hB q.2) q.1.property.le)
    have hv := closed_boundedResolvent_ae_abs_le hg j z r nu p.1 g (mul_nonneg (hB p.2) hT)
      (ih p.2)
    filter_upwards [killedLoadMultiplier_ae f v.1, closed_load_ae_abs_le f, hv] with x hx hf hV
    change |killedLoadMultiplier f v.1 x| ≤ B f * ((B p.2 / (p.1 : ℝ)) * T)
    rw [hx, abs_mul]
    have hb : (p.1 : ℝ)⁻¹ * (B p.2 * T) = (B p.2 / (p.1 : ℝ)) * T := by ring
    exact mul_le_mul hf (hV.trans_eq hb) (abs_nonneg _) (hB f)

/-- Essential-supremum form of the bound for the outermost load. -/
theorem closed_iteratedLoad_eLpNorm_top_le {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    let Q := openCube z r
    let B (g : KilledBoundedLoad Q) := (eLpNorm g.1 ∞ (volume.restrict Q)).toReal
    eLpNorm (killedIteratedLoad hg j z r nu f tail).1 ∞ (volume.restrict Q) ≤
      ENNReal.ofReal (B f * (tail.map fun p => B p.2 / (p.1 : ℝ)).prod) := by
  intro Q B
  rw [eLpNorm_exponent_top (killedIteratedLoad hg j z r nu f tail).2.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  simpa only [Real.norm_eq_abs] using closed_iteratedLoad_ae_abs_le hg j z r nu f tail

end SpontaneousStochasticity.Closed
