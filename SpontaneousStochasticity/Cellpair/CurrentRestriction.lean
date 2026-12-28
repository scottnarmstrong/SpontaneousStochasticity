module

public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence

/-! # Restricting a current and its divergence to a subdomain -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory TopologicalSpace
open scoped Distributions

/-- Both components of a current restrict to the smaller domain and preserve
the defining distributional identity there. -/
theorem exists_cellpair_current_restriction {d : ℕ} {U V : Opens (Vec d)}
    (hVU : V ≤ U) (j : CurrentWithDivergence U) :
    ∃ jV : CurrentWithDivergence V,
      ((fun x => jV.1.1 x) =ᵐ[volume.restrict (V : Set (Vec d))] (fun x => j.1.1 x)) ∧
        ((fun x => jV.1.2 x) =ᵐ[volume.restrict (V : Set (Vec d))] (fun x => j.1.2 x)) := by
  let μ := volume.restrict (V : Set (Vec d))
  have hμ : μ ≤ volume.restrict (U : Set (Vec d)) := Measure.restrict_mono hVU le_rfl
  have hp := (Lp.memLp j.1.1).mono_measure hμ
  have hg := (Lp.memLp j.1.2).mono_measure hμ
  let p := hp.toLp _
  let g := hg.toLp _
  refine ⟨⟨(p, g), ?_⟩, hp.coeFn_toLp, hg.coeFn_toLp⟩
  intro φ
  let ψ : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hVU⟩
  have hright (x : Vec d) (hx : x ∉ (V : Set (Vec d))) : j.1.2 x * φ x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), mul_zero]
  have hleft (x : Vec d) (hx : x ∉ (V : Set (Vec d))) :
      (∑ i, j.1.1 x i * fderiv ℝ (⇑φ) x (basisVec i)) = 0 := by
    have hnt : x ∉ tsupport (⇑φ : Vec d → ℝ) := fun h => hx (φ.tsupport_subset h)
    have he : (⇑φ : Vec d → ℝ) =ᶠ[nhds x] 0 :=
      (isClosed_tsupport (f := ⇑φ)).isOpen_compl.eventually_mem hnt |>.mono
        (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
    rw [he.fderiv_eq]
    simp
  calc
    _ = ∫ x in (V : Set (Vec d)), ∑ i, j.1.1 x i * fderiv ℝ (⇑φ) x (basisVec i) := by
      apply integral_congr_ae
      filter_upwards [hp.coeFn_toLp] with x hx
      change p x = j.1.1 x at hx
      change (∑ i, p x i * fderiv ℝ (⇑φ) x (basisVec i)) = _
      rw [hx]
    _ = ∫ x in (U : Set (Vec d)), ∑ i, j.1.1 x i * fderiv ℝ (⇑φ) x (basisVec i) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hleft x (fun h => hx (hVU h)))]
    _ = ∫ x in (U : Set (Vec d)), j.1.2 x * φ x := j.2 ψ
    _ = ∫ x in (V : Set (Vec d)), j.1.2 x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hright,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hright x (fun h => hx (hVU h)))]
    _ = _ := integral_congr_ae (hg.coeFn_toLp.mono fun _ hx => congrArg (· * _) hx.symm)

end SpontaneousStochasticity.Cellpair
