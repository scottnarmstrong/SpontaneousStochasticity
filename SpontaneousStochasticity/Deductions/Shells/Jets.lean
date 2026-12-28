module
public import SpontaneousStochasticity.Deductions.InterfacesRemarks
public import SpontaneousStochasticity.Gaussian.Field.Identification
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import SpontaneousStochasticity.Deductions.Shells.Limits

/-! # Joint Gaussianity of the continuous jet on the closed cube -/

open MeasureTheory ProbabilityTheory Filter Homogenization SpontaneousStochasticity.Gaussian
open Algsuperdiff.Frozen.Assumptions
open scoped Topology NNReal Matrix.Norms.Elementwise
@[expose] public noncomputable section
namespace SpontaneousStochasticity.Deductions.Shells
variable {d : ℕ}

abbrev Fiber (d : ℕ) := Fin d → Fin d → ℝ × (Fin d → ℝ) × (Fin d → Fin d → ℝ)
abbrev Jet (d : ℕ) := C(ShellCube d, Fiber d)
abbrev Noise (d : ℕ) := GaussianNoiseIndex d → ℝ

local instance : BorelSpace (Fiber d) := by
  unfold Fiber
  apply Pi.borelSpace

def point (x : ShellCube d) : Vec d := fun i => x i

/-- Restriction of the three continuous components is Borel measurable. -/
theorem measurable_jet : Measurable (shellJet (d := d)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  apply Continuous.measurable
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  have h := ShellField.continuous_eval (point x)
  have h' := ShellField.continuous_eval_deriv (point x)
  have h'' := ShellField.continuous_eval_secondDeriv (point x)
  change Continuous fun j : ShellField d => (j (point x) i k,
    fun v => j.deriv (point x) (basisVec v) i k,
    fun v u => j.secondDeriv (point x) (basisVec v) (basisVec u) i k)
  fun_prop

def field (a : ℝ) (ψ : Vec d → ℝ) (w : Noise d) : Jet d :=
  shellJet (gaussianZeroShellField d a ψ w)

theorem measurable_field (a : ℝ) (ψ : Vec d → ℝ) : Measurable (field a ψ) :=
  measurable_jet.comp (measurable_gaussianZeroShellField d a ψ)

abbrev Coord (d : ℕ) := Fin d × Fin d × Option (Fin d × Option (Fin d))

def test {ψ : Vec d → ℝ} (h : IsShellProfile d ψ) (x : ShellCube d) :
    Option (Fin d × Option (Fin d)) → GaussianSpatialL2 d
  | none => profileTranslateLp h (point x)
  | some (v, none) => gaussianProfileFirstTest h (point x) (basisVec v)
  | some (v, some u) => gaussianProfileSecondTest h (point x) (basisVec v) (basisVec u)

def sample {ψ : Vec d → ℝ} (h : IsShellProfile d ψ) (x : ShellCube d)
    (c : Coord d) : Noise d → ℝ :=
  matrixNoiseValue c.1 c.2.1 (test h x c.2.2)

private def decode (I : Finset (ShellCube d)) :
    (I × Coord d → ℝ) →ₗ[ℝ] (I → Fiber d) where
  toFun z x i k := (z (x,i,k,none), fun v => z (x,i,k,some (v,none)),
    fun v u => z (x,i,k,some (v,some u)))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem field_ae {ψ : Vec d → ℝ} (h : IsShellProfile d ψ) (a : ℝ)
    (x : ShellCube d) :
    ∀ᵐ w ∂noiseLaw (GaussianNoiseIndex d), ∀ i k, field a ψ w x i k =
      (a * sample h x (i,k,none) w, fun v => a * sample h x (i,k,some (v,none)) w,
       fun v u => a * sample h x (i,k,some (v,some u)) w) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
  filter_upwards [gaussianZeroShellField_apply_ae h a (point x) i k,
    ae_all_iff.mpr (fun v => gaussianZeroShellField_deriv_ae h a (point x) (basisVec v) i k),
    ae_all_iff.mpr (fun v => ae_all_iff.mpr fun u =>
      gaussianZeroShellField_secondDeriv_ae h a (point x) (basisVec v) (basisVec u) i k)]
    with w hw hv hu
  exact Prod.ext hw (Prod.ext (funext hv) (funext fun v => funext (hu v)))

/-- All amplitudes use the same noise, simultaneously on a dense subset of the cube. -/
theorem field_scale {ψ : Vec d → ℝ} (h : IsShellProfile d ψ) (a : ℝ) :
    field a ψ =ᵐ[noiseLaw (GaussianNoiseIndex d)] fun w => a • field 1 ψ w := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense (ShellCube d)
  filter_upwards [(ae_ball_iff hs).mpr (fun x _ => field_ae h a x),
    (ae_ball_iff hs).mpr (fun x _ => field_ae h 1 x)] with w ha h1
  apply ContinuousMap.coe_injective
  funext y
  refine Set.EqOn.closure (s := s) ?_ (field a ψ w).continuous (a • field 1 ψ w).continuous (hd y)
  intro x hx
  funext i k
  change field a ψ w x i k = a • field 1 ψ w x i k
  rw [ha x hx i k, h1 x hx i k]
  simp [Prod.smul_mk, Pi.smul_def]

private theorem sample_gaussian {ψ : Vec d → ℝ} (h : IsShellProfile d ψ)
    (I : Finset (ShellCube d)) :
    HasGaussianLaw (fun w : Noise d => fun p : I × Coord d => sample h p.1 p.2 w)
      (noiseLaw (GaussianNoiseIndex d)) := by
  have hg := isGaussianProcess_matrixNoiseValue (fun p : I × Coord d => p.2.1)
    (fun p => p.2.2.1) (fun p => test h p.1 p.2.2.2)
  let A : (↥(Finset.univ : Finset (I × Coord d)) → ℝ) →ₗ[ℝ] (I × Coord d → ℝ) :=
    { toFun := fun z p => z ⟨p, Finset.mem_univ _⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact (hg.hasGaussianLaw Finset.univ).map A.toContinuousLinearMap

/-- The white-noise representation identifies every jet coordinate with a
centered Gaussian evaluation, including mixed second derivatives. -/
theorem field_gaussian {ψ : Vec d → ℝ} (h : IsShellProfile d ψ) (a : ℝ) :
    IsGaussian ((noiseLaw (GaussianNoiseIndex d)).map (field a ψ)) := by
  apply gaussian_continuous (measurable_field a ψ)
  intro I L
  let Z := fun w : Noise d => fun p : I × Coord d => sample h p.1 p.2 w
  let B := L.comp (a • (decode I).toContinuousLinearMap)
  have hg : HasGaussianLaw Z (noiseLaw (GaussianNoiseIndex d)) := sample_gaussian h I
  have he : (fun w => L (fun i => field a ψ w i)) =ᵐ[noiseLaw (GaussianNoiseIndex d)]
      fun w => B (Z w) := by
    filter_upwards [ae_all_iff.mpr fun i : I => field_ae h a i] with w hw
    apply congrArg L
    funext x i k
    exact hw x i k
  refine ⟨(hg.map_fun B).congr he.symm, ?_⟩
  rw [integral_congr_ae he, B.integral_comp_comm hg.integrable]
  have hz : ∫ w, Z w ∂noiseLaw (GaussianNoiseIndex d) = 0 := by
    funext p
    rw [eval_integral (f := Z) (fun i => (memLp_matrixNoiseValue i.2.1 i.2.2.1
      (test h i.1 i.2.2.2)).integrable (by norm_num))]
    exact integral_matrixNoiseValue _ _ _
  rw [hz, map_zero]
