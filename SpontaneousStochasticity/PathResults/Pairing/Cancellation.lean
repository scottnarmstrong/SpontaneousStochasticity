module

public import SpontaneousStochasticity.PathResults.Pairing.Heat
import SpontaneousStochasticity.PathResults.Pairing.Integration
import SpontaneousStochasticity.Viscous.Exist.Representative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Cancellation of the backward heat derivative in the Green pairing -/

public section

namespace SpontaneousStochasticity.PathResults.Pairing

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {z : Vec d} {r a h : ℝ}

variable {U V W Z : ℝ → Wave d}

theorem back_mem {s : ℝ} (hs : s ∈ Icc 0 h) : h - s ∈ Icc 0 h :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self h hs.1⟩

theorem back_cont (hw : ContinuousOn (Function.uncurry W) (Icc 0 h ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun s => W (h-s)) (Icc 0 h ×ˢ univ) :=
  hw.comp (f := fun p : ℝ × Vec d => (h-p.1,p.2)) (by fun_prop)
    (fun _ hp => ⟨back_mem hp.1,mem_univ _⟩)

private theorem time_slice (hu : ContinuousOn (Function.uncurry U) (Icc 0 h ×ˢ Q))
    {x : Vec d} (hx : x ∈ Q) : ContinuousOn (fun s => U s x) (Icc 0 h) :=
  hu.comp (f := fun s => (s,x)) (by fun_prop) (fun _ hs => ⟨hs,hx⟩)

private theorem product_increment {u v w q : ℝ → ℂ}
    (hh : 0 < h) (hu : ContinuousOn u (Icc 0 h)) (hv : ContinuousOn v (Icc 0 h))
    (hw : ContinuousOn w (Icc 0 h)) (hq : ContinuousOn q (Icc 0 h))
    (du : ∀ s ∈ Ioo 0 h, HasDerivAt u ((a : ℂ) * v s) s)
    (dw : ∀ s ∈ Ioo 0 h, HasDerivAt w ((a : ℂ) * q s) s) :
    (a : ℂ) * (u h * w 0) - (a : ℂ) * (u 0 * w h) =
      (a : ℂ)^2 * (∫ s in Ioc 0 h, v s * w (h-s)) -
      (a : ℂ)^2 * (∫ s in Ioc 0 h, u s * q (h-s)) := by
  let A (s : ℝ) := (a : ℂ) * (u s * w (h-s))
  let B (s : ℝ) := v s * w (h-s)
  let J (s : ℝ) := u s * q (h-s)
  have hc : ContinuousOn (fun s => w (h-s)) (Icc 0 h) :=
    hw.comp (f := fun s => h-s) (by fun_prop) (fun _ => back_mem)
  have cb : ContinuousOn B (Icc 0 h) := hv.mul hc
  have cj : ContinuousOn J (Icc 0 h) :=
    hu.mul (hq.comp (f := fun s => h-s) (by fun_prop) (fun _ => back_mem))
  have da (s) (hs : s ∈ Ioo 0 h) :
      HasDerivAt A ((a : ℂ)^2 * B s - (a : ℂ)^2 * J s) s := by
    have ht : h - s ∈ Ioo 0 h := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
    have d : HasDerivAt (fun t => w (h-t)) (-((a : ℂ) * q (h-s))) s := by
      simpa only [neg_smul, one_smul] using!
        (dw _ ht).scomp s ((hasDerivAt_id' s).const_sub h)
    convert ((du _ hs).mul d).const_mul (a : ℂ) using 1
    unfold B J
    ring
  have ci : ContinuousOn (fun s => (a : ℂ)^2 * B s - (a : ℂ)^2 * J s) (Icc 0 h) :=
    (continuousOn_const.mul cb).sub (continuousOn_const.mul cj)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le
    (show ContinuousOn A (Icc 0 h) from continuousOn_const.mul (hu.mul hc))
    da (ci.intervalIntegrable_of_Icc hh.le)
  rw [intervalIntegral.integral_of_le hh.le, integral_sub, integral_const_mul,
    integral_const_mul] at he
  · simpa only [A, B, J, sub_self, sub_zero] using he.symm
  · exact ((cb.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul _
  · exact ((cj.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul _

private theorem product_joint (hu : Trace (openCube z r) h U)
    (hw : ContinuousOn (Function.uncurry W) (Icc 0 h ×ˢ univ)) :
    joint (openCube z r) h (fun s x => U s x * W (h-s) x) ∧
      ∀ s ∈ Icc 0 h, IntegrableOn (fun x => U s x * W (h-s) x) (openCube z r) :=
  joint_cont (hu.cont.mul ((back_cont hw).mono (prod_mono (Subset.refl _) (subset_univ _))))

/-- Integrating the product rule in time and space cancels the term with
the second Laplacian. This identity has no diffusion error. -/
theorem cancel (hh : 0 < h) (hu : Trace (openCube z r) h U)
    (hv : Trace (openCube z r) h V)
    (hw : ContinuousOn (Function.uncurry W) (Icc 0 h ×ˢ univ))
    (hz : ContinuousOn (Function.uncurry Z) (Icc 0 h ×ˢ univ))
    (du : ∀ s ∈ Ioo 0 h, ∀ x ∈ openCube z r,
      HasDerivAt (fun t => U t x) ((a : ℂ) * V s x) s)
    (dw : ∀ s ∈ Ioo 0 h, ∀ x, HasDerivAt (fun t => W t x) ((a : ℂ) * Z s x) s) :
    let Q := openCube z r
    let B := fun s x => V s x * W (h-s) x
    let J := fun s x => U s x * Z (h-s) x
    (∀ s ∈ Icc 0 h, IntegrableOn (B s) Q) ∧
    IntegrableOn (fun s => ∫ x in Q, B s x) (Ioc 0 h) ∧
    IntegrableOn (fun s => ∫ x in Q, J s x) (Ioc 0 h) ∧
    (a : ℂ) * (∫ x in Q, U h x * W 0 x) - (a : ℂ) * (∫ x in Q, U 0 x * W h x) =
      (a : ℂ)^2 * (∫ s in Ioc 0 h, ∫ x in Q, B s x) -
      (a : ℂ)^2 * (∫ s in Ioc 0 h, ∫ x in Q, J s x) := by
  obtain ⟨hb, hib⟩ := product_joint hv hw
  have hj := (product_joint hu hz).1
  have hi := (product_joint hu hw).2
  have hi₀ := hi 0 (left_mem_Icc.mpr hh.le)
  have hi₁ := hi h (right_mem_Icc.mpr hh.le)
  simp only [sub_zero, sub_self] at hi₀ hi₁
  refine ⟨hib, joint.time hb, joint.time hj, ?_⟩
  rw [← joint.swap_integrals hb, ← joint.swap_integrals hj,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi₁.integrable.const_mul _) (hi₀.integrable.const_mul _),
    ← integral_sub ((joint.space hb).integrable.const_mul _) ((joint.space hj).integrable.const_mul _)]
  apply setIntegral_congr_fun (viscousCube_domain z r).1.measurableSet
  intro x hx
  exact product_increment hh (time_slice hu.cont (subset_closure hx))
    (time_slice hv.cont (subset_closure hx)) (time_slice hw (mem_univ x))
    (time_slice hz (mem_univ x)) (fun s hs => du s hs x hx) (fun s hs => dw s hs x)

end

end SpontaneousStochasticity.PathResults.Pairing
