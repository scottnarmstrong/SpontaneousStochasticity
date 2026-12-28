module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # Local convolution and decomposition of the flux -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Smoothed

open MeasureTheory Homogenization Grad Interfaces.Common
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Radial Compare Algsuperdiff.Frozen.Assumptions
open scoped Matrix.Norms.Elementwise

variable {ζ : Vec d → ℝ} {m : ℤ} {g f : Vec d → Vec d} {a b : CoeffField d}

theorem global_smooth (hζ : IsKernel ζ) (m : ℤ) (g : Vec d → Vec d) (x : Vec d) :
    smooth ζ m g x = ∫ y, radialMollifier ζ m (x - y) • HilbertVec.ofVec (g y) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hs := (Energy.block_mollifier_origin_support m hζ.1 hζ.2.1 hζ.2.2.2.2.1).2.2
  have hz : radialMollifier ζ m (x - y) = 0 := by
    rw [← neg_sub y x]
    by_contra hn
    have hh := hs (subset_tsupport (f := fun u => radialMollifier ζ m (-u)) hn)
    apply hy
    rw [Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_zero_right] at hh
    rwa [cube, Classical.openCube_eq_supBall _ (by positivity), Metric.mem_ball, dist_eq_norm]
  rw [hz, zero_smul]

theorem at_zero (hζ : IsKernel ζ) (m : ℤ) (g : Vec d → Vec d) :
    smooth ζ m g 0 = ∫ y, radialMollifier ζ m (-y) • HilbertVec.ofVec (g y) := by
  simp only [global_smooth hζ, zero_sub]

theorem shift (hζ : IsKernel ζ) (m : ℤ) (g : ShellSequence d → Vec d → Vec d)
    (hg : ∀ ω x y, g (ShellField.translateSequence x ω) y = g ω (y + x))
    (x : Vec d) (ω : ShellSequence d) :
    smooth ζ m (g ω) x = smooth ζ m (g (ShellField.translateSequence x ω)) 0 := by
  rw [global_smooth hζ, at_zero hζ]
  rw [← (measurePreserving_add_right volume x).integral_comp
    (MeasurableEquiv.addRight x).measurableEmbedding
    (fun y => radialMollifier ζ m (x - y) • HilbertVec.ofVec (g ω y))]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by dsimp only; rw [hg, show x - (y + x) = -y by abel]

theorem grad_shift (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ))
    (r : ℤ) (adj : Bool) (e : Vec d) (ω : ShellSequence d) (x y : Vec d) :
    gradient hP ν r adj e (ShellField.translateSequence x ω) y =
      gradient hP ν r adj e ω (y + x) := by
  simp only [gradient, blockGradientRealization, shellRealization, comparison_translate_add]

private theorem weighted (hζ : IsKernel ζ) (ha : Continuous a) (hg : MemVectorL2 (cube 0 m) g) :
    IntegrableOn (fun x => radialMollifier ζ m (0 - x) •
      matToHilbertOperator d (a x) (HilbertVec.ofVec (g x))) (cube 0 m) := by
  have hQ := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)
  have hk : Continuous (fun x => radialMollifier ζ m (0 - x)) := by
    simp only [zero_sub]
    exact (Energy.block_mollifier_origin_support m hζ.1 hζ.2.1 hζ.2.2.2.2.1).1.continuous
  let k := fun x => radialMollifier ζ m (0 - x)
  let μ := volume.restrict (cube (0 : Vec d) m)
  let : IsFiniteMeasure μ := hQ.isFiniteMeasure_restrict_volume
  let F := fun x => k x • matToHilbertOperator d (a x)
  have hc : Continuous F := hk.smul ((matToHilbertOperator d).continuous.comp ha)
  obtain ⟨C, hC⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  have hF : MemLp F ∞ μ := MemLp.of_bound hc.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hQ.isOpen.measurableSet fun x hx => hC x (subset_closure hx))
  let v : Vec d → HilbertVec d := fun x => HilbertVec.ofVec (g x)
  have hv : MemLp v 2 μ := (HilbertVec.ofVecL d).comp_memLp' hg
  have hh : MemLp (fun x => F x (v x)) 2 μ :=
    hF.of_bilin (fun f a => f a) 1 hv (continuous_fst.clm_apply continuous_snd)
      (ae_of_all _ fun x => by simpa only [one_mul] using (F x).le_opNNNorm (v x))
  exact hh.integrable (by norm_num)

private theorem identity_apply (v : HilbertVec d) : matToHilbertOperator d 1 v = v := by
  apply HilbertVec.ext
  intro i
  simp [HilbertVec.applyMat_apply, matVecMul, Matrix.one_apply]

private theorem weighted_id (hζ : IsKernel ζ) (hg : MemVectorL2 (cube 0 m) g) :
    IntegrableOn (fun x => radialMollifier ζ m (0 - x) • HilbertVec.ofVec (g x)) (cube 0 m) := by
  simpa only [identity_apply] using weighted hζ (a := fun _ => 1) continuous_const hg

theorem smooth_sub (hζ : IsKernel ζ) (hg : MemVectorL2 (cube 0 m) g)
    (hf : MemVectorL2 (cube 0 m) f) :
    smooth ζ m (g - f) 0 = smooth ζ m g 0 - smooth ζ m f 0 := by
  unfold smooth
  simp only [Pi.sub_apply, show ∀ u v : Vec d, HilbertVec.ofVec (u - v) =
    HilbertVec.ofVec u - HilbertVec.ofVec v from (HilbertVec.ofVecL d).map_sub, smul_sub]
  exact integral_sub (weighted_id hζ hg) (weighted_id hζ hf)

theorem error_eq (hζ : IsKernel ζ) (ha : Continuous a) (hg : MemVectorL2 (cube 0 m) g)
    {s : ℝ} (hs : 0 < s) :
    fluxError ζ m s a g 0 =
      s⁻¹ • smooth ζ m (fun x => matVecMul (a x) (g x)) 0 - smooth ζ m g 0 := by
  let L := matToHilbertOperator d
  let v := fun x => HilbertVec.ofVec (g x)
  let k := fun x => radialMollifier ζ m (0 - x)
  change s⁻¹ • (∫ x in cube 0 m, k x • L (a x - scalarMatrix s) (v x)) =
    s⁻¹ • (∫ x in cube 0 m, k x • L (a x) (v x)) - ∫ x in cube 0 m, k x • v x
  simp_rw [scalarMatrix, map_sub, map_smul, sub_apply, smul_apply, show ∀ w, L 1 w = w from
    identity_apply, smul_sub, smul_comm (k _) s]
  have hi : IntegrableOn (fun x => s • k x • v x) (cube 0 m) := (weighted_id hζ hg).smul s
  rw [integral_sub (weighted hζ ha hg) hi, integral_smul,
    smul_sub, inv_smul_smul₀ hs.ne']

theorem error_sub (hζ : IsKernel ζ) (ha : Continuous a) (hg : MemVectorL2 (cube 0 m) g)
    (hf : MemVectorL2 (cube 0 m) f) (s : ℝ) :
    fluxError ζ m s a (g - f) 0 = fluxError ζ m s a g 0 - fluxError ζ m s a f 0 := by
  let A := fun x => a x - scalarMatrix s
  have hA : Continuous A := ha.sub continuous_const
  let L := matToHilbertOperator d
  let k := fun x => radialMollifier ζ m (0 - x)
  let T (u : Vec d → Vec d) := fun x => k x • L (A x) (HilbertVec.ofVec (u x))
  change s⁻¹ • (∫ x in cube 0 m, T (g - f) x) =
    s⁻¹ • (∫ x in cube 0 m, T g x) - s⁻¹ • ∫ x in cube 0 m, T f x
  have he : T (g - f) = fun x => T g x - T f x := by
    funext x
    simp only [T, Pi.sub_apply, show ∀ u v : Vec d, HilbertVec.ofVec (u - v) =
      HilbertVec.ofVec u - HilbertVec.ofVec v from (HilbertVec.ofVecL d).map_sub, map_sub, smul_sub]
  rw [he, integral_sub (weighted hζ hA hg) (weighted hζ hA hf), smul_sub]

theorem error_add (hζ : IsKernel ζ) (ha : Continuous a) (hb : Continuous b)
    (hg : MemVectorL2 (cube 0 m) g) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    fluxError ζ m s (fun x => a x + (c * s) • b x) g 0 =
      fluxError ζ m s a g 0 + c • smooth ζ m (fun x => matVecMul (b x) (g x)) 0 := by
  rw [error_eq (a := fun x => a x + (c * s) • b x) hζ (ha.add ((continuous_const (y := c * s)).smul hb)) hg hs, error_eq hζ ha hg hs]
  let L := matToHilbertOperator d
  let k := fun x => radialMollifier ζ m (0 - x)
  let v := fun x => HilbertVec.ofVec (g x)
  have he : smooth ζ m (fun x => matVecMul (a x + (c * s) • b x) (g x)) 0 =
      smooth ζ m (fun x => matVecMul (a x) (g x)) 0 +
      (c * s) • smooth ζ m (fun x => matVecMul (b x) (g x)) 0 := by
    change (∫ x in cube 0 m, k x • L (a x + (c * s) • b x) (v x)) =
      (∫ x in cube 0 m, k x • L (a x) (v x)) + (c * s) • ∫ x in cube 0 m, k x • L (b x) (v x)
    simp_rw [map_add, map_smul, add_apply, smul_apply, smul_add, smul_comm (k _) (c * s)]
    have hi : IntegrableOn (fun x => (c * s) • k x • L (b x) (v x)) (cube 0 m) :=
      (weighted hζ hb hg).smul (c * s)
    rw [integral_add (weighted hζ ha hg) hi, integral_smul]
  rw [he, smul_add, smul_smul, show s⁻¹ * (c * s) = c by field_simp]
  abel

end SpontaneousStochasticity.BlockExpansion.Smoothed
