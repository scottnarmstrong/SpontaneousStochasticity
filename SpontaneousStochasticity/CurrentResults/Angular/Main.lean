module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Yaglom
import SpontaneousStochasticity.CurrentResults.Angular.Smooth
import SpontaneousStochasticity.CurrentResults.Angular.Density
import SpontaneousStochasticity.Yaglom.Local.WeakDivergence
import SpontaneousStochasticity.Yaglom.Local.Sobolev
import SpontaneousStochasticity.Yaglom.Surface.Flux

/-! # Angular flux for arbitrary Sobolev currents

Compact scalar approximations give weak divergence on every separation ball.
A ball containing the support of a separation test gives the global identity.
-/

namespace SpontaneousStochasticity.CurrentResults

open Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

namespace Angular

variable {d : ℕ}

local notation "E" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure E)

/-- Pass the product rule to the limit uniformly in the separation. -/
private theorem weak_limit {s A G : ℝ} {χ f : Vec d → ℝ} {a : CurrentImage d}
    {g : WholeL2 d} (M : Window (1 - s) χ) (hq : 0 ≤ 1 - s)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : WindowSource s a g χ)
    (ha : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ A) (hg : ‖g‖ ≤ G)
    {V : E → L²} (hV : Orbit (1 - s) f V)
    (hF : Continuous (M.flux a V)) (hB : Continuous (M.scalar a g f V)) (r : PosReal) :
    HasWeakDivergence (fun y : SepBall d r => M.flux a V y.1)
      (fun y => M.scalar a g f V y.1) := by
  have hf : Image (1 - s) f (V 0) := shift_zero f ▸ hV 0
  obtain ⟨u, err, herr, hu⟩ := density hf.bound
  choose U hU hdiv using fun n => smooth_fields M hχ hs (hu n).1 (hu n).2.1
  have hlim : Tendsto (fun n => 2 * M.cost A G * err n) atTop (𝓝 0) := by
    simpa only [mul_zero] using herr.const_mul (2 * M.cost A G)
  exact local_weakDivergence_limit hlim (hF.comp continuous_subtype_val)
    (hB.comp continuous_subtype_val) (fun n => hdiv n r)
    (fun n y => M.compare hq ha hg (hU n) hV (hu n).2.2 y.1)

/-- Every compact separation test is supported in some open ball. -/
private theorem ambient {F : E → E} {B : E → ℝ}
    (hdiv : ∀ r : PosReal, HasWeakDivergence (fun y : SepBall d r => F y.1) (fun y => B y.1))
    (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    Integrable (fun y => B y * φ y) ∧ Integrable (fun y => fderiv ℝ φ y (F y)) ∧
    (∫ y, B y * φ y) = -(∫ y, fderiv ℝ φ y (F y)) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : E)
  let r : PosReal := ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
  have hs : tsupport φ ⊆ SepBall d r := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let ψ : 𝓓(separationOpen d r, ℝ) := ⟨φ, hφ, hc, hs⟩
  let a := fun y => B y * φ y
  let b := fun y => fderiv ℝ φ y (F y)
  have hm : MeasurableSet (SepBall d r) := Metric.isOpen_ball.measurableSet
  have ha (y : E) (hy : y ∉ SepBall d r) : a y = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)))
  have hb (y : E) (hy : y ∉ SepBall d r) : b y = 0 := by
    unfold b
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (hs h)), zero_apply]
  obtain ⟨hia, hib, he⟩ := hdiv r ψ
  have hia' : IntegrableOn a (SepBall d r) := (integrableOn_iff_comap_subtypeVal hm).mpr hia
  have hib' : IntegrableOn b (SepBall d r) := (integrableOn_iff_comap_subtypeVal hm).mpr hib
  refine ⟨(integrableOn_iff_integrable_of_support_subset ?_).mp hia',
    (integrableOn_iff_integrable_of_support_subset ?_).mp hib', ?_⟩
  · exact fun y hy => by_contra fun hn => hy (ha y hn)
  · exact fun y hy => by_contra fun hn => hy (hb y hn)
  · change (∫ y, a y) = -(∫ y, b y)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ha,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hb,
      ← integral_subtype_comap hm, ← integral_subtype_comap hm]
    exact he

end Angular

open Angular

/-- Lemma 12.6. For a Sobolev current with a local source, the increment flux
has the corrected source as its weak divergence. Its spherical mean equals
the ball mean of that source times the radius divided by the dimension. -/
public theorem angularFlux : angularFluxStmt := by
  intro d hd s hs hs' χ hχ hc A G hA hG
  have hq : 0 ≤ 1 - s := sub_nonneg.mpr hs'
  obtain ⟨M⟩ := window_exists hq (by linarith) χ hχ hc
  refine ⟨M.constant A G s, mul_nonneg (M.cost_nonneg hA hG) (by positivity), ?_⟩
  intro _J a g _hJ ha hg hsrc W N hW
  obtain ⟨V, hV⟩ := orbit_exists (local_sobolev_lower (show 1 - s ≤ s by linarith) hW)
  have he := M.estimate hs hs' ha hg hW hV
  obtain ⟨hF, hB⟩ := fields_continuous hs he
  have h := ambient (weak_limit M hq hχ hsrc ha hg hV hF hB)
  exact ⟨_, _, M.fields hq a g W hV, he, h, fun r =>
    sphereMean_ballMean_of_weakDivergence (by omega) r _ _ hF hB
      (fun φ hφ hφc => (h φ hφ hφc).2.2)⟩

end SpontaneousStochasticity.CurrentResults
