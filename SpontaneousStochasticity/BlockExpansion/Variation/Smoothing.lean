module

public import SpontaneousStochasticity.BlockExpansion.Variation.Equation
import Homogenization.Geometry.Translation
import SpontaneousStochasticity.Perturb.SmoothLoad

/-! # Translation and linearity of the localized convolution -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.Variation

open MeasureTheory Homogenization Grad Pairing Interfaces.Common Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

variable {m : ℤ} {ζ : Vec d → ℝ} {x : Vec d}

theorem smooth_shift (g : Vec d → Vec d) (x : Vec d) :
    smooth ζ m g x = smooth ζ m (fun y => g (y+x)) 0 := by
  have he : cube x m = translateSet x (cube 0 m) := by
    ext y
    rw [mem_translateSet_iff_sub_mem, cube_ball, cube_ball, Metric.mem_ball, Metric.mem_ball,
      dist_eq_norm, dist_zero_right]
  unfold smooth
  rw [he, ← setIntegral_comp_addRight_translateSet]
  simp only [show ∀ y, x - (y+x) = 0 - y by intro y; abel]

theorem measurable_gradient (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (adj : Bool) (e : Vec d) :
    Measurable (Function.uncurry (gradient hP ν r adj e)) := by
  exact measurable_const.add ((HilbertVec.continuousLinearEquivVec d).continuous.measurable.comp
    (measurable_shellRealization (Lp.stronglyMeasurable (correction hP ν r adj e)).measurable))

theorem measurable_smooth (hζ : IsKernel ζ) {g : ShellSequence d → Vec d → Vec d}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : ShellSequence d × Vec d => smooth ζ m (g z.1) z.2) := by
  let k := fun y : Vec d => Radial.radialMollifier ζ m (0-y)
  have hk : Continuous k := continuous_const.mul (hζ.1.continuous.comp
    (by fun_prop))
  let f := fun z : ShellSequence d × Vec d => fun y : Vec d =>
    k y • HilbertVec.ofVec (g z.1 (y+z.2))
  have hm : Measurable (Function.uncurry f) :=
    (hk.measurable.comp measurable_snd).smul ((HilbertVec.ofVecL d).continuous.measurable.comp
      (hg.comp ((measurable_fst.fst).prodMk (measurable_snd.add measurable_fst.snd))))
  let := cube_finite (0 : Vec d) m
  have h : Measurable (fun z => ∫ y in cube 0 m, f z y) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  convert h using 1
  funext z
  exact smooth_shift _ _

theorem smooth_integrable (hζ : IsKernel ζ) {g : Vec d → Vec d}
    (hg : MemVectorL2 (cube x m) g) : IntegrableOn
    (fun y => Radial.radialMollifier ζ m (x-y) • HilbertVec.ofVec (g y)) (cube x m) := by
  let := cube_finite x m
  let k := fun y : Vec d => Radial.radialMollifier ζ m (x-y)
  have hk : Continuous k := continuous_const.mul (hζ.1.continuous.comp
    (by fun_prop))
  have hc : IsCompact (closure (cube x m)) := by
    rw [cube_ball]
    exact Metric.isBounded_ball.isCompact_closure
  have hl := Perturb.perturb_memLp_top_of_continuousOn_closure
    (cube_open x m).measurableSet hc hk.continuousOn
  have hv : MemLp (HilbertVec.ofVec ∘ g) 2 (volume.restrict (cube x m)) :=
    (HilbertVec.ofVecL d).comp_memLp' hg
  have hi : MemLp (k • (HilbertVec.ofVec ∘ g)) 2 (volume.restrict (cube x m)) := hl.smul hv
  exact hi.integrable (by norm_num)

theorem smooth_sub (hζ : IsKernel ζ) {g f : Vec d → Vec d}
    (hg : MemVectorL2 (cube x m) g) (hf : MemVectorL2 (cube x m) f) :
    smooth ζ m (g - f) x = smooth ζ m g x - smooth ζ m f x := by
  unfold smooth
  rw [← integral_sub (smooth_integrable hζ hg) (smooth_integrable hζ hf)]
  congr 1
  funext y
  rw [Pi.sub_apply, ← smul_sub]
  exact congrArg (_ • ·) ((HilbertVec.ofVecL d).map_sub _ _)

theorem smooth_sum (hζ : IsKernel ζ) (c : Vec d) {f : Fin d → Vec d → Vec d}
    (hf : ∀ i, MemVectorL2 (cube x m) (f i)) :
    smooth ζ m (fun y => ∑ i, c i • f i y) x = ∑ i, c i • smooth ζ m (f i) x := by
  let k := fun y => Radial.radialMollifier ζ m (x-y)
  let v := fun i y => c i • k y • HilbertVec.ofVec (f i y)
  have hv (i) (_ : i ∈ Finset.univ) : IntegrableOn (v i) (cube x m) :=
    Integrable.smul (c i) (smooth_integrable hζ (hf i))
  have he (y) : k y • HilbertVec.ofVec (∑ i, c i • f i y) = ∑ i, v i y := by
    change k y • HilbertVec.ofVecL d (∑ i, c i • f i y) = _
    rw [map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]; rfl
  change (∫ y in cube x m, k y • HilbertVec.ofVec (∑ i, c i • f i y)) = _
  simp_rw [he]
  rw [integral_finsetSum _ hv]
  exact Finset.sum_congr rfl fun i _ => integral_smul _ _

variable (b : Expansion hP)

theorem error_translation (ω : ShellSequence d) (x : Vec d) :
    smooth ζ b.m (b.dw ω) x - shellRealization b.q ω x =
      smooth ζ b.m (b.dw (ShellField.translateSequence x ω)) 0 -
        b.q (ShellField.translateSequence x ω) := by
  rw [smooth_shift]
  have he : (fun y => b.dw ω (y + x)) = b.dw (ShellField.translateSequence x ω) := by
    funext y
    simp only [Expansion.dw, Expansion.du, Expansion.dv, gradient, blockGradientRealization,
      Pi.sub_apply, shellRealization, Compare.comparison_translate_add]
  rw [he]
  rfl

theorem inner_cube (hx : x ∈ b.Q 4) : cube x b.m ⊆ b.Q 5 := by
  intro y hy
  rw [Expansion.Q, cube_ball, Metric.mem_ball] at hx ⊢
  rw [cube_ball, Metric.mem_ball] at hy
  rw [zpow_add₀ (by norm_num), zpow_ofNat] at hx ⊢
  linarith only [dist_triangle y x 0, hx, hy, show 0 < (3 : ℝ)^b.m by positivity]

theorem smooth_dw (hζ : IsKernel ζ) :
    ∀ᵐ ω ∂P.toMeasure, smooth ζ b.m (b.dv ω) 0 - HilbertVec.ofVec b.e =
      smooth ζ b.m (b.dw ω) 0 + (smooth ζ b.m (b.du ω) 0 - HilbertVec.ofVec b.e) := by
  filter_upwards [pinned_solves b.top b.m, pinned_solves b.old b.m] with ω hv hu
  rw [show b.dw ω = b.dv ω - b.du ω from rfl, smooth_sub hζ (solves_grad hv) (solves_grad hu)]
  abel

theorem basis_expansion (p : HilbertVec d) :
    ∑ i, p.toVec i • HilbertVec.ofVec (basisVec i) = p := by
  have hv : ∑ i, p.toVec i • basisVec i = p.toVec := by
    ext i
    simp [Finset.sum_apply, basisVec, Pi.single_apply]
  have h := congrArg (HilbertVec.ofVecL d) hv
  rw [map_sum] at h
  simp_rw [map_smul] at h
  exact h.trans (HilbertVec.ofVec_toVec _)

/-- The smoothed remainder separates into the linearization error, the
spatial change of slope and the centered mollified basis gradients. -/
theorem smooth_remainder (hζ : IsKernel ζ) (hx : x ∈ b.Q 4)
    (hw : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (b.w ω) (b.dw ω) (b.load b.v ω)) :
    ∀ᵐ ω ∂P.toMeasure, smooth ζ b.m (b.remainderGrad ω) x =
      (smooth ζ b.m (b.dw ω) x - shellRealization b.q ω x) +
        (shellRealization b.q ω x - b.q ω) -
        ∑ i, (b.q ω).toVec i • (smooth ζ b.m (axis b i ω) x - HilbertVec.ofVec (basisVec i)) := by
  filter_upwards [hw, axes_solve b] with ω hω hax
  have hg := solves_grad (restrict_solves hω (cube_open _ _) (inner_cube b hx))
  let f := fun i => axis b i ω
  have hf (i) : MemVectorL2 (cube x b.m) (f i) :=
    solves_grad (restrict_solves (hax i) (cube_open _ _) (inner_cube b hx))
  let c := (b.q ω).toVec
  have hs : MemVectorL2 (cube x b.m) (fun y => ∑ i, c i • f i y) :=
    memLp_finsetSum Finset.univ fun i _ => (hf i).const_smul (c i)
  rw [show b.remainderGrad ω = b.dw ω - (fun y => ∑ i, c i • f i y) from rfl,
    smooth_sub hζ hg hs, smooth_sum hζ c hf]
  simp_rw [smul_sub, Finset.sum_sub_distrib, basis_expansion]
  dsimp only [c, f]
  abel

end SpontaneousStochasticity.BlockExpansion.Variation
