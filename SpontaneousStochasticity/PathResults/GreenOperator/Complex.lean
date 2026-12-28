module

public import SpontaneousStochasticity.PathResults.GreenOperator.Scalar
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Complex linearity and boundedness of the Dirichlet solution

Real linear combinations pass from L² to the continuous representatives on
the open cube. Comparison with the solution of the unit source problem gives
a uniform bound without a positive discount.
-/

public section

namespace SpontaneousStochasticity.PathResults.GreenOperator

open Homogenization MeasureTheory Set
open scoped ENNReal

variable {d : ℕ} {Q : Set (Vec d)} {ν : ℝ} {k : CoeffField d}

private theorem combine_ae {f g h : Vec d → ℝ} {F G H : ScalarL2 Q}
    (hf : F =ᵐ[volume.restrict Q] f) (hg : G =ᵐ[volume.restrict Q] g)
    (hh : H =ᵐ[volume.restrict Q] h) (a b : ℝ) :
    ⇑(F + a • G + b • H) =ᵐ[volume.restrict Q] fun x => f x + a * g x + b * h x := by
  filter_upwards [Lp.coeFn_add (F + a • G) (b • H), Lp.coeFn_add F (a • G),
    Lp.coeFn_smul a G, Lp.coeFn_smul b H, hf, hg, hh] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, Pi.add_apply, h₂, h₃, h₄, Pi.smul_apply, smul_eq_mul, h₅, h₆, h₇]

private theorem combine (t : ScalarTheory Q ν k) (ho : IsOpen Q)
    {f g h l u v w y : Vec d → ℝ}
    (hu : represents Q ν 0 k f u) (hv : represents Q ν 0 k g v)
    (hw : represents Q ν 0 k h w) (hy : represents Q ν 0 k l y)
    (a b : ℝ) (hl : l =ᵐ[volume.restrict Q] fun x => f x + a * g x + b * h x) (x : Vec d) :
    y x = u x + a * v x + b * w x := by
  obtain ⟨R, -, hR⟩ := t.operator
  obtain ⟨F, hf, hF⟩ := hR _ _ hu
  obtain ⟨G, hg, hG⟩ := hR _ _ hv
  obtain ⟨H, hh, hH⟩ := hR _ _ hw
  obtain ⟨L, hl', hL⟩ := hR _ _ hy
  have he : L = F + a • G + b • H :=
    Lp.ext ((hl'.trans hl).trans (combine_ae hf hg hh a b).symm)
  rw [he, map_add, map_add, map_smul, map_smul] at hL
  have hae := hL.symm.trans (combine_ae hF hG hH a b)
  by_cases hx : x ∈ Q
  · exact Measure.eqOn_open_of_ae_eq hae ho hy.1.continuousOn
      ((hu.1.add (continuous_const.mul hv.1)).add (continuous_const.mul hw.1)).continuousOn hx
  · simp [hy.2.1 x hx, hu.2.1 x hx, hv.2.1 x hx, hw.2.1 x hx]

private theorem scalar_unique (t : ScalarTheory Q ν k) (ho : IsOpen Q)
    {f g u v : Vec d → ℝ} (hu : represents Q ν 0 k f u) (hv : represents Q ν 0 k g v)
    (he : f =ᵐ[volume.restrict Q] g) (x : Vec d) : u x = v x := by
  obtain ⟨R, -, hR⟩ := t.operator
  obtain ⟨F, hf, hF⟩ := hR _ _ hu
  obtain ⟨G, hg, hG⟩ := hR _ _ hv
  have h : F = G := Lp.ext ((hf.trans he).trans hg.symm)
  rw [h] at hF
  by_cases hx : x ∈ Q
  · exact Measure.eqOn_open_of_ae_eq (hF.symm.trans hG) ho hu.1.continuousOn hv.1.continuousOn hx
  · rw [hu.2.1 _ hx, hv.2.1 _ hx]

/-- Every essentially bounded complex source has a Dirichlet solution. -/
theorem ScalarTheory.complex (t : ScalarTheory Q ν k) {f : Wave d}
    (hf : MemLp f ∞ (volume.restrict Q)) : ∃ v, greenValue Q ν k f v := by
  obtain ⟨u, hu⟩ := t.solve (fun x => (f x).re) (Complex.reCLM.comp_memLp' hf)
  obtain ⟨v, hv⟩ := t.solve (fun x => (f x).im) (Complex.imCLM.comp_memLp' hf)
  exact ⟨fun x => ⟨u x, v x⟩, hu, hv⟩

/-- Solutions coincide everywhere for loads agreeing almost everywhere. -/
theorem ScalarTheory.unique (t : ScalarTheory Q ν k) (ho : IsOpen Q)
    {f g u v : Wave d} (hu : greenValue Q ν k f u) (hv : greenValue Q ν k g v)
    (he : f =ᵐ[volume.restrict Q] g) : u = v := by
  funext x
  exact Complex.ext (scalar_unique t ho hu.1 hv.1 (he.mono fun _ h => congrArg Complex.re h) x)
    (scalar_unique t ho hu.2 hv.2 (he.mono fun _ h => congrArg Complex.im h) x)

/-- Real linearity on the two components yields complex linearity. -/
theorem ScalarTheory.linear (t : ScalarTheory Q ν k) (ho : IsOpen Q)
    {f g u v w : Wave d} {c : ℂ} (hu : greenValue Q ν k f u)
    (hv : greenValue Q ν k g v) (hw : greenValue Q ν k (f + c • g) w) :
    w = u + c • v := by
  funext x
  apply Complex.ext
  · have h := combine t ho hu.1 hv.1 hv.2 hw.1 c.re (-c.im)
      (Filter.Eventually.of_forall fun y => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re]
        ring) x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re]
    rw [h]
    ring
  · have h := combine t ho hu.2 hv.2 hv.1 hw.2 c.re c.im
      (Filter.Eventually.of_forall fun y => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im]
        ring) x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im]
    rw [h]
    ring

/-- The two components give a continuous global solution with zero exterior values. -/
theorem regular {f v : Wave d} (hv : greenValue Q ν k f v) :
    Continuous v ∧ ∀ x ∉ Q, v x = 0 := by
  constructor
  · have h := (Complex.continuous_ofReal.comp hv.1.1).add
      ((Complex.continuous_ofReal.comp hv.2.1).mul (continuous_const (y := Complex.I)))
    exact h.congr fun x => Complex.re_add_im (v x)
  · exact fun x hx => Complex.ext (hv.1.2.1 x hx) (hv.2.2.1 x hx)

private theorem compare_unit (t : ScalarTheory Q ν k) {f v w : Vec d → ℝ}
    (hv : represents Q ν 0 k f v) (hw : represents Q ν 0 k (fun _ => 1) w)
    (hf : ∀ᵐ x ∂volume.restrict Q, |f x| ≤ 1) :
    ∀ᵐ x ∂volume.restrict Q, |v x| ≤ w x := by
  obtain ⟨R, hp, hR⟩ := t.operator
  obtain ⟨F, he, hF⟩ := hR _ _ hv
  obtain ⟨U, hu, hU⟩ := hR _ _ hw
  have h₁ := hp (U - F) (by
    filter_upwards [Lp.coeFn_sub U F, hu, he, hf] with x hx hx₁ hx₂ hx₃
    rw [hx, Pi.sub_apply, hx₁, hx₂]
    exact sub_nonneg.mpr (abs_le.mp hx₃).2)
  have h₂ := hp (U + F) (by
    filter_upwards [Lp.coeFn_add U F, hu, he, hf] with x hx hx₁ hx₂ hx₃
    rw [hx, Pi.add_apply, hx₁, hx₂]
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp hx₃).1)
  rw [map_sub] at h₁
  rw [map_add] at h₂
  filter_upwards [Lp.coeFn_sub (R U) (R F), Lp.coeFn_add (R U) (R F), hU, hF, h₁, h₂]
    with x hsub hadd hu' hf' h₁' h₂'
  rw [hsub, Pi.sub_apply, hu', hf'] at h₁'
  rw [hadd, Pi.add_apply, hu', hf'] at h₂'
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg'.mpr h₂', sub_nonneg.mp h₁'⟩

/-- A bound on the whole complex unit ball from the bounded torsion function. -/
theorem ScalarTheory.bounded (t : ScalarTheory Q ν k)
    (hQ : IsOpenBoundedConvexDomain Q) :
    ∃ B : ℝ, ∀ f v, greenValue Q ν k f v →
      (∀ᵐ x ∂volume.restrict Q, ‖f x‖ ≤ 1) → ∀ᵐ x ∂volume.restrict Q, ‖v x‖ ≤ B := by
  let := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨w, hw⟩ := t.solve _ (memLp_const (1 : ℝ))
  obtain ⟨C, hC⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hw.1.continuousOn
  refine ⟨C + C, fun f v hv hf => ?_⟩
  have hr := compare_unit t hv.1 hw (hf.mono fun x hx => (Complex.abs_re_le_norm (f x)).trans hx)
  have hi := compare_unit t hv.2 hw (hf.mono fun x hx => (Complex.abs_im_le_norm (f x)).trans hx)
  filter_upwards [hr, hi, ae_restrict_mem hQ.isOpen.measurableSet] with x h₁ h₂ hx
  have h := (le_abs_self (w x)).trans (hC x (subset_closure hx))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h₁.trans h) (h₂.trans h))

end SpontaneousStochasticity.PathResults.GreenOperator
