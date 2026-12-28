module

import Homogenization.CoarseGraining.ThetaEllipticity
import Homogenization.Sobolev.H1.BasicLemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SpontaneousStochasticity.CurrentResults.Angular.Pairings
public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Deductions.Dictionary.Endpoint
import SpontaneousStochasticity.Yaglom.SmoothBalance.DivergenceTest
import SpontaneousStochasticity.Yaglom.Sphere.Moment
import SpontaneousStochasticity.Yaglom.SmoothBalance.Autocorrelation
import SpontaneousStochasticity.Yaglom.SmoothBalance.FluxPairing
import SpontaneousStochasticity.Yaglom.SmoothBalance.Pairing
import SpontaneousStochasticity.Yaglom.SmoothBalance.Radial
import SpontaneousStochasticity.Yaglom.SmoothBalance.SmoothDictionary
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
import SpontaneousStochasticity.Yaglom.SmoothScalar.Variational
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import SpontaneousStochasticity.Yaglom.Surface.Basic
import SpontaneousStochasticity.Yaglom.Surface.Flux
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density

/-! # The smooth two-point law
The order-zero case of Lemma 12.6 converts a divergence identity to a spherical mean.
Remark 12.4 is first proved on test functions and then extended by H¹ density.
The full current in Lemma 12.1 gives the translated source and the molecular term. -/

namespace SpontaneousStochasticity.Deductions.Dictionary

/- Order-zero complex representatives and the real integral on the whole space. -/

noncomputable section

open Yaglom CurrentResults Filter Homogenization MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ}

open TemperedDistribution Angular

abbrev Field (d : ℕ) := Lp (EVec d) 2 (volume : Measure (Vec d))

def coord (j : Field d) (i : Fin d) : WholeL2 d :=
  ((EuclideanSpace.proj i : EVec d →L[ℝ] ℝ).comp_memLp' (Lp.memLp j) |>.restrict Set.univ).toLp (fun x => j x i)

theorem coord_ae (j : Field d) (i : Fin d) :
    ⇑(coord j i) =ᵐ[volume] fun x => j x i := by
  unfold coord
  have he : ⇑(coord j i) =ᵐ[volume.restrict Set.univ] fun x => j x i :=
    (((EuclideanSpace.proj i : EVec d →L[ℝ] ℝ).comp_memLp' (Lp.memLp j)).restrict Set.univ).coeFn_toLp
  exact ((ae_restrict_iff' MeasurableSet.univ).mp he).mono fun _ hx => hx trivial

def liftReal (u : WholeL2 d) := (exists_complexL2 u).choose

theorem liftReal_ae (u : WholeL2 d) :
    ∀ᵐ x ∂(volume : Measure (EVec d)), liftReal u x = Complex.ofReal (u (WithLp.ofLp x)) :=
  (exists_complexL2 u).choose_spec

theorem realPair (u v : WholeL2 d) :
    pair (liftReal u) (liftReal v) = inner ℝ u v := by
  unfold pair
  rw [L2.inner_def]
  change Complex.reCLM (∫ x, inner ℂ (liftReal u x) (liftReal v x)) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (liftReal u) (liftReal v)),
    (balance_inner_ae (u := u) (v := v) .rfl .rfl).2]
  let e := MeasurableEquiv.toLp 2 (Vec d)
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  rw [← he.integral_comp' (fun x : EVec d => Complex.reCLM (inner ℂ (liftReal u x) (liftReal v x)))]
  apply integral_congr_ae
  filter_upwards [he.quasiMeasurePreserving.ae_eq_comp (liftReal_ae u),
    he.quasiMeasurePreserving.ae_eq_comp (liftReal_ae v)] with x hx hy
  change liftReal u (e x) = Complex.ofReal (u x) at hx
  change liftReal v (e x) = Complex.ofReal (v x) at hy
  change (inner ℂ (liftReal u (e x)) (liftReal v (e x))).re = u x * v x
  rw [hx, hy, RCLike.inner_apply]
  simp [mul_comm]

def images (j : Field d) : CurrentImage d := fun i => liftReal (coord j i)

theorem represents (j : Field d) :
    RepresentsCurrent 1 (fun i => Lp.toTemperedDistribution (images j i)) (images j) := by
  intro i
  refine ⟨by rw [sub_self, besselPotential_zero]; rfl, ?_⟩
  filter_upwards [liftReal_ae (coord j i)] with x hx
  exact congrArg Complex.im hx

theorem imageReal {f : Vec d → ℝ} {u : WholeL2 d} (hu : ⇑u =ᵐ[volume] f) :
    Image (1 - 1) f (liftReal u) := by
  refine ⟨liftReal u, ?_, by rw [sub_self, besselPotential_zero]; rfl⟩
  filter_upwards [liftReal_ae u, (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp hu]
    with x hx hy
  exact hx.trans (congrArg Complex.ofReal hy)

theorem dualIntegral (j : Field d) {ψ : Vec d → Vec d} (v : Field d)
    (hv : (fun x => WithLp.ofLp (v x)) =ᵐ[volume] ψ) :
    DualValue 1 (images j) ψ (∫ x, vecDot (WithLp.ofLp (j x)) (ψ x)) := by
  have he (i : Fin d) : ⇑(coord v i) =ᵐ[volume] fun x => ψ x i := by
    filter_upwards [hv, coord_ae v i] with x hx hi
    exact hi.trans (congrFun hx i)
  have hp (i : Fin d) := balance_inner_ae (coord_ae j i) (he i)
  have eq : (∫ x, vecDot (WithLp.ofLp (j x)) (ψ x)) =
      ∑ i, pair (images j i) (liftReal (coord v i)) := by
    unfold vecDot
    rw [integral_finsetSum _ (fun i _ => (hp i).1)]
    exact Finset.sum_congr rfl fun i _ => ((hp i).2.symm.trans (realPair _ _).symm)
  rw [eq]
  exact dual_of_images (V := fun i => liftReal (coord v i)) fun i => imageReal (he i)

theorem projection (j : Field d) (u : WholeL2 d) (y : EVec d) (i : Fin d)
    {z : ℝ} (hz : DualValue 1 (images j)
      (fun x k => if k = i then 1 * (u (x + WithLp.ofLp y) - u x) else 0) z) :
    z = inner ℝ (coord j i) (balanceIncrement u y) := by
  let V : CurrentImage d := fun k => if k = i then liftReal (balanceIncrement u y) else 0
  have hv (k : Fin d) : Image (1 - 1)
      (fun x => if k = i then 1 * (u (x + WithLp.ofLp y) - u x) else 0) (V k) := by
    by_cases h : k = i
    · simp only [V, ite_eq_left h, one_mul]
      exact imageReal (balance_increment_ae u y)
    · simp only [V, ite_eq_right h]
      exact image_zero
  rw [dual_eq hz hv, Finset.sum_eq_single i]
  · simpa only [V, ite_true, images] using realPair (coord j i) (balanceIncrement u y)
  · intro k _ hk
    simp [V, hk, pair]
  · simp

theorem correction_zero (j : Field d) {f : Vec d → ℝ} {z : ℝ}
    (hz : DualValue 1 (images j) (fun x i => f x *
      fderiv ℝ (fun _ : Vec d => (1 : ℝ)) x (basisVec i)) z) : z = 0 := by
  have he : (fun x i => f x * fderiv ℝ (fun _ : Vec d => (1 : ℝ)) x (basisVec i)) =
      fun _ _ => (0 : ℝ) := by funext x i; simp
  rw [he] at hz
  rw [dual_eq (V := 0) hz (fun _ => image_zero)]
  simp [pair]

theorem wholePair (j : Field d) (e : EVec d) (u : WholeL2 d) :
    inner ℝ (balanceDirection e (balanceGrad j)) u =
      ∑ i, inner ℝ (coord j i) u * e i := by
  have hp (i : Fin d) := balance_inner_ae (coord_ae j i) (v := u) .rfl
  rw [(balance_inner_ae (balance_direction_ae e (balanceGrad j)) (v := u) .rfl).2]
  simp only [(hp _).2, scalarProduct, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (hp i).1.mul_const (e i))]
  apply integral_congr_ae
  filter_upwards [balance_grad_ae j] with x hx
  rw [hx, real_inner_comm, smoothScalar_inner_eq_vecDot, vecDot, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Lemma 12.6 for an L² vector field with a global L² source. -/
theorem wholeFlux (ang : angularFluxStmt) (hd : 2 ≤ d) (j : Field d) (g u : WholeL2 d)
    (hs : ∀ φ : 𝓓((⊤ : Opens (Vec d)), ℝ), ∫ x, vecDot (WithLp.ofLp (j x))
      (fun i => fderiv ℝ (⇑φ) x (basisVec i)) = ∫ x, g x * φ x)
    {N : ℝ} (hu : HasSobolevNormLE 1 (⇑u) N) :
    AngularIdentity (fun y => WithLp.toLp 2 (fun i => inner ℝ (coord j i) (balanceIncrement u y)))
      (fun y => inner ℝ g (balanceTranslate y u)) := by
  have hw : WindowSource 1 (images j) g (fun _ => 1) := by
    refine ⟨⊤, Set.subset_univ _, fun φ => ?_⟩
    have hm := φ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) φ.hasCompactSupport
    obtain ⟨v, _, hφ, hv⟩ := exists_smooth_test_pair φ.contDiff hm (fun i =>
      ((φ.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous.clm_apply continuous_const).memLp_of_hasCompactSupport (p := 2)
        (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (basisVec i)))
    refine ⟨(balance_inner_ae (u := g) .rfl hφ).1, ?_⟩
    rw [← hs φ]
    exact dualIntegral j v.2 hv
  obtain ⟨C, _, hc⟩ := ang d hd 1 (by norm_num) le_rfl _ (contDiff_const (c := (1 : ℝ)))
    (.inr rfl) _ _ (Real.sqrt_nonneg _) (norm_nonneg g)
  obtain ⟨F, B, hFB, _, hi⟩ := hc _ _ g (represents j) le_rfl le_rfl hw u N hu
  have hf : F = fun y => WithLp.toLp 2 (fun i => inner ℝ (coord j i) (balanceIncrement u y)) := by
    funext y
    ext i
    exact projection j u y i ((hFB y).1 i)
  have hb : B = fun y => inner ℝ g (balanceTranslate y u) := by
    funext y
    obtain ⟨z, hz, he⟩ := (hFB y).2.2
    rw [he, correction_zero j hz, sub_zero, (balance_inner_ae (u := g) .rfl
      (balance_translate_ae u y)).2]
    simp only [one_mul, scalarProduct]
  rwa [hf, hb] at hi

end

/- Skew cancellation and the two whole-space currents of Remark 12.4. -/

noncomputable section

open Yaglom CurrentResults Filter Homogenization MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ}

open scoped Matrix.Norms.Elementwise

def matrixAction (A : Mat d) : EVec d →ₗ[ℝ] EVec d where
  toFun v := WithLp.toLp 2 (matVecMul A (WithLp.ofLp v))
  map_add' u v := by
    apply WithLp.ofLp_injective
    exact matVecMul_add A _ _
  map_smul' c v := by
    apply WithLp.ofLp_injective
    exact matVecMul_smul A _ _

theorem matrixAction_measurable (A : Vec d → Mat d) (hA : Continuous A)
    (u : Field d) : AEStronglyMeasurable (fun x => matrixAction (A x) (u x)) volume := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have he : AEStronglyMeasurable (fun x => WithLp.ofLp (u x)) volume :=
    e.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  let a : Vec d → (Fin d → Fin d → ℝ) := fun x i j => A x i j
  have ha : Continuous a :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_pi_iff.mp (continuous_pi_iff.mp hA i) j
  have hc : Continuous (fun p : (Fin d → Fin d → ℝ) × Vec d => matVecMul p.1 p.2) := by
    unfold matVecMul
    fun_prop
  have hm : AEStronglyMeasurable a volume := ha.aestronglyMeasurable
  exact e.symm.continuous.comp_aestronglyMeasurable
    (hc.comp_aestronglyMeasurable (hm.prodMk he))

def matrixMultiplier (A : Vec d → Mat d) (hA : Continuous A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x z, ‖matrixAction (A x) z‖ ≤ C * ‖z‖) : Field d →L[ℝ] Field d :=
  smoothScalar_multiplier (fun x => matrixAction (A x)) hC (matrixAction_measurable A hA) hbound

theorem matrixMultiplier_ae (A : Vec d → Mat d) (hA : Continuous A) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x z, ‖matrixAction (A x) z‖ ≤ C * ‖z‖) (u : Field d) :
    (⇑(matrixMultiplier A hA hC hbound u)) =ᵐ[volume]
      fun x => WithLp.toLp 2 (matVecMul (A x) (WithLp.ofLp (u x))) :=
  smoothScalar_multiplier_ae _ _ _ _ _

private theorem matrixMultiplier_bound (A : Vec d → Mat d) (hA : Continuous A)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x z, ‖matrixAction (A x) z‖ ≤ C * ‖z‖)
    (u : Field d) :
    ‖matrixMultiplier A hA hC hbound u‖ ≤ C * ‖u‖ :=
  smoothScalar_multiplier_bound _ _ _ _ _

theorem stream_bounded (h : SmoothStream d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖h.1 x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.2.2.1.exists_bound_of_continuous h.2.1.continuous
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

def streamMultiplier (h : SmoothStream d) : Field d →L[ℝ] Field d :=
  matrixMultiplier h.1 h.2.1.continuous
    (mul_nonneg (Nat.cast_nonneg _) (Classical.choose_spec (stream_bounded h)).1)
    (fun x z => (smoothScalar_matVec_norm_le _ _).trans (by
      gcongr
      exact (Classical.choose_spec (stream_bounded h)).2 x))

theorem streamMultiplier_ae (h : SmoothStream d) (u : Field d) :
    (⇑(streamMultiplier h u)) =ᵐ[volume]
      fun x => WithLp.toLp 2 (matVecMul (h.1 x) (WithLp.ofLp (u x))) :=
  matrixMultiplier_ae _ _ _ _ _

theorem skew_diagonal (h : SmoothStream d) (u : Field d) :
    inner ℝ (streamMultiplier h u) u = 0 := by
  rw [MeasureTheory.L2.inner_def, ← integral_zero (α := Vec d) (μ := volume) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [streamMultiplier_ae h u] with x hx
  rw [hx, smoothScalar_inner_eq_vecDot]
  change vecDot (matVecMul (h.1 x) (WithLp.ofLp (u x))) (WithLp.ofLp (u x)) = 0
  set v := WithLp.ofLp (u x)
  have he : vecDot (matVecMul (h.1 x) v) v = -vecDot (matVecMul (h.1 x) v) v := by
    calc
      _ = vecDot v (matVecMul (matTranspose (h.1 x)) v) :=
        (vecDot_matVecMul_transpose v v (h.1 x)).symm
      _ = _ := by rw [h.2.2.2 x, neg_matVecMul, vecDot_neg_right, vecDot_comm v]
  linarith only [he]
def coordDeriv (f : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  fderiv ℝ f x (basisVec i)

theorem partial_smooth {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (coordDeriv f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem partial_support {f : Vec d → ℝ} (hf : HasCompactSupport f)
    (i : Fin d) : HasCompactSupport (coordDeriv f i) :=
  hf.fderiv_apply (𝕜 := ℝ) (basisVec i)

private theorem skew_hessian_cancel (h : SmoothStream d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Vec d) :
    (∑ i, ∑ j, h.1 x i j * coordDeriv (coordDeriv f j) i x) = 0 := by
  let g (i j : Fin d) := h.1 x i j * coordDeriv (coordDeriv f j) i x
  have hskew (i j : Fin d) : g i j = -g j i := by
    have hij : h.1 x i j = -h.1 x j i :=
      congrArg (fun A : Mat d => A j i) (h.2.2.2 x)
    change h.1 x i j * coordDeriv (coordDeriv f j) i x = -(h.1 x j i * coordDeriv (coordDeriv f i) j x)
    rw [show coordDeriv (coordDeriv f j) i x = coordDeriv (coordDeriv f i) j x from
      smoothScalar_mixed_deriv hf x (basisVec j) (basisVec i)]
    rw [hij, neg_mul]
  change (∑ i, ∑ j, g i j) = 0
  have hg : (∑ i, ∑ j, g i j) = -(∑ i, ∑ j, g i j) := by
    calc
      _ = ∑ j, ∑ i, g i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -g j i := Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => hskew i j
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [hg]

/-- Integration by parts kills the skew contraction with the scalar Hessian. -/
private theorem smooth_skew_pairing (h : SmoothStream d)
    (psi phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    (∫ x, vecDot (matVecMul (h.1 x) (fun j => coordDeriv psi j x)) (fun i => coordDeriv phi i x)) =
      -(∫ x, vecDot (streamVelocity h x) (fun j => coordDeriv psi j x) * phi x) := by
  let F (i j : Fin d) (x : Vec d) := h.1 x i j * coordDeriv psi j x
  have hentry (i j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x => h.1 x i j) :=
    (contDiff_pi.mp (contDiff_pi.mp h.2.1 i)) j
  have hFs (i j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (F i j) :=
    (hentry i j).mul (partial_smooth psi.contDiff j)
  have hFc (i j : Fin d) : HasCompactSupport (F i j) :=
    (partial_support psi.hasCompactSupport j).mul_left
  have hleft (i j : Fin d) : Integrable (fun x => F i j x * coordDeriv phi i x) :=
    ((hFs i j).continuous.mul (partial_smooth phi.contDiff i).continuous).integrable_of_hasCompactSupport (hFc i j).mul_right
  have hright (i j : Fin d) : Integrable (fun x => coordDeriv (F i j) i x * phi x) :=
    ((partial_smooth (hFs i j) i).continuous.mul phi.continuous).integrable_of_hasCompactSupport phi.hasCompactSupport.mul_left
  have hibp (i j : Fin d) :
      (∫ x, F i j x * coordDeriv phi i x) = -(∫ x, coordDeriv (F i j) i x * phi x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := basisVec i)
      (hright i j) (hleft i j)
      (((hFs i j).continuous.mul phi.continuous).integrable_of_hasCompactSupport
        phi.hasCompactSupport.mul_left)
      (fun x _ => (hFs i j).differentiable (by simp) x)
      (fun x _ => phi.contDiff.differentiable (by simp) x)
  have hdiv (x : Vec d) :
      (∑ i, ∑ j, coordDeriv (F i j) i x * phi x) =
        vecDot (streamVelocity h x) (fun j => coordDeriv psi j x) * phi x := by
    simp only [← Finset.sum_mul]
    congr 1
    have he (i j : Fin d) :
        coordDeriv (F i j) i x = coordDeriv (fun y => h.1 y i j) i x * coordDeriv psi j x +
          h.1 x i j * coordDeriv (coordDeriv psi j) i x := by
      unfold coordDeriv F
      rw [fderiv_fun_mul ((hentry i j).differentiable (by simp) x)
        ((partial_smooth psi.contDiff j).differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul, coordDeriv]
      ring_nf
      rfl
    simp only [he, Finset.sum_add_distrib, skew_hessian_cancel h psi.contDiff x, add_zero]
    rw [Finset.sum_comm]
    simp only [vecDot, streamVelocity, coordDeriv, Finset.sum_mul]
  calc
    _ = ∫ x, ∑ i, ∑ j, F i j x * coordDeriv phi i x := by
      simp only [vecDot, matVecMul, Finset.sum_mul, F]
    _ = ∑ i, ∑ j, ∫ x, F i j x * coordDeriv phi i x := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hleft i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hleft i j)
    _ = -(∑ i, ∑ j, ∫ x, coordDeriv (F i j) i x * phi x) := by
      simp only [hibp, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i, ∑ j, coordDeriv (F i j) i x * phi x) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hright i j))]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hright i j)).symm
    _ = _ := by simp only [hdiv]

private theorem exists_vectorClass {F : Vec d → Vec d} (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    ∃ v : Field d, (fun x => WithLp.ofLp (v x)) =ᵐ[volume] F := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let G := fun x => e.symm (F x)
  have hc : Continuous G := e.symm.continuous.comp hF
  have hs : HasCompactSupport G := hFc.comp_left (map_zero e.symm)
  let hm := hc.memLp_of_hasCompactSupport (μ := volume) (p := 2) hs
  exact ⟨hm.toLp G, hm.coeFn_toLp.mono fun _ hx => congrArg WithLp.ofLp hx⟩

theorem gradient_test_continuous (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    Continuous (fun x i => coordDeriv phi i x) :=
  continuous_pi fun i => (partial_smooth phi.contDiff i).continuous

theorem gradient_test_support (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    HasCompactSupport (fun x i => coordDeriv phi i x) := by
  apply HasCompactSupport.of_support_subset_isCompact (phi.hasCompactSupport.fderiv ℝ)
  intro x hx
  apply Set.mem_of_subset_of_mem subset_closure
  intro hn
  apply hx
  funext i
  exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i)) hn

theorem vec_integral (u v : Field d) {F G : Vec d → Vec d}
    (hu : (fun x => WithLp.ofLp (u x)) =ᵐ[volume] F)
    (hv : (fun x => WithLp.ofLp (v x)) =ᵐ[volume] G) :
    Integrable (fun x => vecDot (F x) (G x)) ∧
      (∫ x, vecDot (F x) (G x)) = inner ℝ u v := by
  have he : (fun x => inner ℝ (u x) (v x)) =ᵐ[volume] fun x => vecDot (F x) (G x) := by
    filter_upwards [hu, hv] with x hx hy
    change WithLp.ofLp (u x) = F x at hx
    change WithLp.ofLp (v x) = G x at hy
    rw [smoothScalar_inner_eq_vecDot, hx, hy]
  exact ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℝ) u v).congr he,
    (integral_congr_ae he).symm.trans (MeasureTheory.L2.inner_def u v).symm⟩

theorem skew_pairing (h : SmoothStream d) (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    Integrable (fun x => vecDot (matVecMul (h.1 x) (WithLp.ofLp (w.2 x)))
      (fun i => coordDeriv phi i x)) ∧
    (∫ x, vecDot (matVecMul (h.1 x) (WithLp.ofLp (w.2 x))) (fun i => coordDeriv phi i x)) =
      -(∫ x, vecDot (streamVelocity h x) (WithLp.ofLp (w.2 x)) * phi x) := by
  let K (x : Vec d) := matVecMul (matTranspose (h.1 x)) (fun i => coordDeriv phi i x)
  let V (x : Vec d) := phi x • streamVelocity h x
  have hK : Continuous K := by
    apply continuous_pi
    intro i
    change Continuous (fun x => ∑ j, h.1 x j i * coordDeriv phi j x)
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_pi_iff.mp (continuous_pi_iff.mp h.2.1.continuous j)) i).mul
        (continuous_pi_iff.mp (gradient_test_continuous phi) j)
  have hKc : HasCompactSupport K := by
    apply HasCompactSupport.of_support_subset_isCompact (gradient_test_support phi)
    intro x hx
    apply subset_closure
    intro hn
    apply hx
    change (fun i => coordDeriv phi i x) = 0 at hn
    rw [show K x = matVecMul (matTranspose (h.1 x)) (fun i => coordDeriv phi i x) from rfl, hn]
    ext i
    simp [matVecMul]
  have hV := streamVelocity_smooth_compact_divergence_free h
  obtain ⟨k, hk⟩ := exists_vectorClass hK hKc
  obtain ⟨v, hv⟩ := exists_vectorClass (phi.continuous.smul hV.1.continuous) hV.2.1.smul_left
  have hkPair (u : Field d) :
      Integrable (fun x => vecDot (matVecMul (h.1 x) (WithLp.ofLp (u x)))
        (fun i => coordDeriv phi i x)) ∧
      (∫ x, vecDot (matVecMul (h.1 x) (WithLp.ofLp (u x))) (fun i => coordDeriv phi i x)) =
        inner ℝ u k := by
    simpa only [K, vecDot_matVecMul_transpose] using vec_integral u k Filter.EventuallyEq.rfl hk
  have hvPair (u : Field d) :
      (∫ x, vecDot (streamVelocity h x) (WithLp.ofLp (u x)) * phi x) = inner ℝ u v := by
    calc
      _ = ∫ x, vecDot (WithLp.ofLp (u x)) (V x) := by
        apply integral_congr_ae
        exact .of_forall fun x => by
          change vecDot (streamVelocity h x) (WithLp.ofLp (u x)) * phi x =
            vecDot _ (phi x • streamVelocity h x)
          rw [vecDot_smul_right, vecDot_comm (streamVelocity h x), mul_comm (phi x)]
      _ = _ := (vec_integral u v Filter.EventuallyEq.rfl hv).2
  obtain ⟨psi, seq, hlim, hae⟩ := exists_smooth_h1Pair_tendsto w hw
  have hnode (n : ℕ) : inner ℝ (seq n).2 k = -inner ℝ (seq n).2 v := by
    rw [← (hkPair _).2, ← hvPair]
    have hl := integral_congr_ae ((hae n).2.mono fun x hx =>
      congrArg (fun g : Vec d => vecDot (matVecMul (h.1 x) g) (fun i => coordDeriv phi i x)) hx)
    have hr := integral_congr_ae ((hae n).2.mono fun x hx =>
      congrArg (fun g : Vec d => vecDot (streamVelocity h x) g * phi x) hx)
    exact hl.trans ((smooth_skew_pairing h (psi n) phi).trans (congrArg Neg.neg hr.symm))
  refine ⟨(hkPair w.2).1, ?_⟩
  rw [(hkPair w.2).2, hvPair]
  have hL : Continuous (fun u : H1Pair d => inner ℝ u.2 k) :=
    continuous_snd.inner continuous_const
  have hR : Continuous (fun u : H1Pair d => -inner ℝ u.2 v) :=
    (continuous_snd.inner continuous_const).neg
  exact tendsto_nhds_unique ((hL.tendsto w).comp hlim)
    (((hR.tendsto w).comp hlim).congr fun n => (hnode n).symm)

def drift (h : SmoothStream d) (w : H1Pair d) := balanceAdvection h (balanceGrad w.2)
def skew (h : SmoothStream d) (w : H1Pair d) := -streamMultiplier h w.2

def Source (j : Field d) (g : WholeL2 d) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens (Vec d)), ℝ), ∫ x, vecDot (WithLp.ofLp (j x))
    (fun i => fderiv ℝ (⇑φ) x (basisVec i)) = ∫ x, g x * φ x

theorem testPair (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ v : H1Pair d, HasWeakGradientOn Set.univ (⇑v.1) (fun x => WithLp.ofLp (v.2 x)) ∧
      (⇑v.1) =ᵐ[volume] (⇑φ) ∧ (fun x => WithLp.ofLp (v.2 x)) =ᵐ[volume]
        fun x i => fderiv ℝ (⇑φ) x (basisVec i) :=
  exists_smooth_test_pair φ.contDiff (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    fun i => (partial_smooth φ.contDiff i).continuous.memLp_of_hasCompactSupport
      (partial_support φ.hasCompactSupport i)

/-- The skew current has negative divergence equal to the drift. -/
theorem skewSource (h : SmoothStream d) (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) :
    Source (skew h w) (drift h w) := by
  intro φ
  obtain ⟨v, _, hv, hg⟩ := testPair φ
  rw [(vec_integral (skew h w) v.2 .rfl hg).2, skew, inner_neg_left,
    ← (vec_integral _ v.2 (streamMultiplier_ae h w.2 |>.mono fun _ hx =>
      congrArg WithLp.ofLp hx) hg).2]
  change -(∫ x, vecDot (matVecMul (h.1 x) (WithLp.ofLp (w.2 x)))
    (fun i => coordDeriv φ i x)) = _
  rw [(skew_pairing h w hw φ).2, neg_neg]
  exact integral_congr_ae ((balance_advection_ae h w).symm.mono fun x hx => congrArg (· * φ x) hx)

/-- The advection pairing vanishes by skew symmetry. -/
theorem orthogonal (h : SmoothStream d) (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) :
    inner ℝ (drift h w) w.1 = 0 := by
  obtain ⟨φ, v, hv, ha⟩ := exists_smooth_h1Pair_tendsto w hw
  have he (n : ℕ) : inner ℝ (drift h w) (v n).1 = inner ℝ (skew h w) (v n).2 := by
    rw [(balance_inner_ae (u := drift h w) .rfl (ha n).1).2,
      ← (vec_integral (skew h w) _ .rfl (ha n).2).2]
    exact (skewSource h w hw (φ n)).symm
  have he' : inner ℝ (drift h w) w.1 = inner ℝ (skew h w) w.2 :=
    tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_const_nhds (x := drift h w)).inner (𝕜 := ℝ) (continuous_fst.continuousAt.tendsto.comp hv)) ((tendsto_const_nhds (x := skew h w)).inner (𝕜 := ℝ) (continuous_snd.continuousAt.tendsto.comp hv))
    (Eventually.of_forall he)
  rw [he', skew, inner_neg_left, skew_diagonal, neg_zero]

/-- The current with its molecular part and its translated source. -/
theorem resolventSource (h : SmoothStream d) (ν lam : PosReal) (f : WholeL2 d)
    (w : H1Pair d) (hw : IsSmoothResolvent h ν lam f w) :
    Source (ν.1 • w.2 + skew h w) (f - lam.1 • w.1) := by
  intro φ
  obtain ⟨v, _, hv, hg⟩ := testPair φ
  have hs : (fun x => WithLp.ofLp ((ν.1 • w.2 + skew h w) x)) =ᵐ[volume] fun x =>
      matVecMul (ν.1 • (1 : Mat d) - h.1 x) (WithLp.ofLp (w.2 x)) := by
    unfold skew
    simp only [← sub_eq_add_neg]
    filter_upwards [Lp.coeFn_sub (ν.1 • w.2) (streamMultiplier h w.2),
      Lp.coeFn_smul ν.1 w.2, streamMultiplier_ae h w.2] with x hx hy hz
    simp only [Pi.sub_apply, Pi.smul_apply] at hx hy
    rw [hx, hy, hz, sub_matVecMul, matVecMul_smul_one]
    rfl
  have hp (a : WholeL2 d) : inner ℝ a v.1 = ∫ x, a x * φ x :=
    (balance_inner_ae (u := a) .rfl hv).2
  rw [← hp, inner_sub_left, real_inner_smul_left, hp, hp,
    (vec_integral _ v.2 .rfl hg).2, ← (vec_integral _ v.2 hs hg).2]
  exact eq_sub_of_add_eq' (hw.2 φ)

end

/- Remark 12.4. The increment field and the skew current have the same normal
mean up to the factor −4. The density argument takes place after averaging. -/

noncomputable section

open Yaglom CurrentResults Filter Homogenization MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ}

/-- The increment vector of Remark 12.4 before normal projection. -/
def velocityFlux (h : SmoothStream d) (u : WholeL2 d) (y : EVec d) : EVec d :=
  ∫ x, (increment (⇑u) y x)^2 • (WithLp.toLp 2 (increment (streamVelocity h) y x) : EVec d)

def normal (j : Field d) (u : WholeL2 d) (r : PosReal) (e : UnitSphere d) : ℝ :=
  inner ℝ (balanceDirection e.1 (balanceGrad j)) (balanceIncrement u (r.1 • e.1))

def correlation (a u : WholeL2 d) (y : EVec d) := inner ℝ a (balanceTranslate y u)

theorem angularMean (ang : angularFluxStmt) (hd : 2 ≤ d) {j : Field d} {g : WholeL2 d}
    (hs : Source j g) (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) (r : PosReal) :
    Integrable (normal j w.1 r) (directionMeasure d) ∧
    IntegrableOn (correlation g w.1) (Metric.ball 0 r.1) ∧
    sphereMean (normal j w.1 r) = (r.1 / (d : ℝ)) * ballMean r (correlation g w.1) := by
  obtain ⟨N, hN⟩ := endpoint w hw
  obtain ⟨_, hi⟩ := wholeFlux ang hd j g w.1 hs hN
  have he : normal j w.1 r = fun e : UnitSphere d =>
      inner ℝ (WithLp.toLp 2 (fun i => inner ℝ (coord j i)
        (balanceIncrement w.1 (r.1 • e.1))) : EVec d) e.1 := by
    funext e
    rw [normal, wholePair, smoothScalar_inner_eq_vecDot]
    rfl
  rw [he]
  exact hi r

private theorem expand (a u : WholeL2 d) (ha : inner ℝ a u = 0) (y : EVec d) :
    2 * inner ℝ (balanceIncrement u y) (balanceIncrement a y) =
      -2 * (correlation a u y + correlation a u (-y)) := by
  unfold balanceIncrement correlation
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    LinearIsometry.inner_map_map, real_inner_comm a u, ha,
    real_inner_comm a (balanceTranslate y u), balance_translate_inner u a y,
    real_inner_comm a (balanceTranslate (-y) u)]
  ring

private def currentFlux (j : Field d) (u : WholeL2 d) (y : EVec d) : EVec d :=
  WithLp.toLp 2 (fun i => inner ℝ (coord j i) (balanceIncrement u y))

private theorem currentFlux_continuous (j : Field d) (u : WholeL2 d) :
    Continuous (currentFlux j u) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_const (y := coord j i)).inner ((translateL2_continuous_norm u).1.sub continuous_const))

private theorem currentFlux_normal (j : Field d) (u : WholeL2 d) (r : PosReal)
    (e : UnitSphere d) :
    inner ℝ (currentFlux j u (r.1 • e.1)) e.1 = normal j u r e := by
  rw [normal, wholePair, smoothScalar_inner_eq_vecDot]
  rfl

private theorem currentNormal_integrable (hd : 1 ≤ d) (j : Field d) (u : WholeL2 d) (r : PosReal) :
    Integrable (normal j u r) (directionMeasure d) := by
  let := directionMeasure_isProbabilityMeasure hd
  rw [show normal j u r = _ from funext (fun e => (currentFlux_normal j u r e).symm)]
  exact (((currentFlux_continuous j u).comp (continuous_subtype_val.const_smul r.1)).inner
    continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration by parts in the translated compact test gives the divergence of the current flux. -/
private theorem currentFlux_trace {j : Field d} {g : WholeL2 d} (hs : Source j g)
    (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) (w : H1Pair d)
    (hu : (⇑w.1) =ᵐ[volume] (⇑φ))
    (hg : (fun x => WithLp.ofLp (w.2 x)) =ᵐ[volume] fun x i => fderiv ℝ (⇑φ) x (basisVec i))
    {D : EVec d → EVec d →L[ℝ] WholeL2 d}
    (hDae : ∀ y z, (⇑(D y z)) =ᵐ[volume] fun x => inner ℝ z (w.2 (x + WithLp.ofLp y)))
    (y : EVec d) :
    (∑ i, inner ℝ (coord j i) (D y (WithLp.toLp 2 (basisVec i)))) = correlation g w.1 y := by
  let τ := Homeomorph.addRight (WithLp.ofLp y)
  let φy : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨(⇑φ) ∘ τ, φ.contDiff.comp (contDiff_id.add contDiff_const),
      φ.hasCompactSupport.comp_homeomorph τ, fun _ _ => trivial⟩
  have hm := (measurePreserving_add_right (volume : Measure (Vec d)) (WithLp.ofLp y)).quasiMeasurePreserving
  have hφy (x : Vec d) : fderiv ℝ (⇑φy) x = fderiv ℝ (⇑φ) (x + WithLp.ofLp y) := by
    exact fderiv_comp_add_right (WithLp.ofLp y)
  have hv (i : Fin d) : (⇑(D y (WithLp.toLp 2 (basisVec i)))) =ᵐ[volume]
      (fun x => fderiv ℝ (⇑φy) x (basisVec i)) := by
    filter_upwards [hDae y (WithLp.toLp 2 (basisVec i)), hm.ae_eq_comp hg] with x hx hx'
    rw [hx, hφy, show (WithLp.toLp 2 (basisVec i) : EVec d) = EuclideanSpace.single i 1 from rfl,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    exact congrFun hx' i
  have hi (i : Fin d) := balance_inner_ae (coord_ae j i) (hv i)
  simp_rw [fun i => (hi i).2, scalarProduct]
  rw [← integral_finsetSum _ (fun i _ => (hi i).1)]
  change (∫ x, vecDot (WithLp.ofLp (j x)) (fun i => fderiv ℝ (⇑φy) x (basisVec i))) = _
  rw [hs φy, correlation, (balance_inner_ae (u := g) .rfl
    ((balance_translate_ae w.1 y).trans (hm.ae_eq_comp hu))).2]
  rfl

/-- Remark 12.4 for a compact smooth scalar, including the reflected correlation. -/
theorem compactFlux (hd : 2 ≤ d) (h : SmoothStream d)
    (φ : 𝓓((⊤ : Opens (Vec d)), ℝ)) (r : PosReal) :
    ∃ w : H1Pair d, (⇑w.1) =ᵐ[volume] (⇑φ) ∧
      (fun x => WithLp.ofLp (w.2 x)) =ᵐ[volume] (fun x i => fderiv ℝ (⇑φ) x (basisVec i)) ∧
      sphereMean (fun e => inner ℝ (velocityFlux h w.1 (r.1 • e.1)) e.1) =
        -4 * sphereMean (normal (skew h w) w.1 r) := by
  obtain ⟨w, hw, hu, hg⟩ := testPair φ
  refine ⟨w, hu, hg, ?_⟩
  let a := drift h w
  let b := correlation a w.1
  let j := skew h w
  let F := currentFlux j w.1
  let H (y : EVec d) := (-2 : ℝ) • (F y - F (-y))
  let divY := fun y => -2 * (b y + b (-y))
  obtain ⟨D, hDc, hDer, hDae, _⟩ := translateL2_hasFDerivAt w hw
  let basis (i : Fin d) : EVec d := WithLp.toLp 2 (basisVec i)
  let G (i : Fin d) (y : EVec d) := inner ℝ (coord j i) (D y (basis i))
  have htrace (y : EVec d) : (∑ i, G i y) = b y :=
    currentFlux_trace (skewSource h w hw) φ w hu hg hDae y
  have hF : Continuous F := currentFlux_continuous j w.1
  have hneg : Continuous (fun y : EVec d => F (-y)) := hF.comp continuous_neg
  have hH : Continuous H := (hF.sub hneg).const_smul (-2 : ℝ)
  have hpartial (i : Fin d) (y : EVec d) :
      HasFDerivAt (fun z => F z i) ((innerSL ℝ (coord j i)).comp (D y)) y :=
    (innerSL ℝ (coord j i)).hasFDerivAt.comp y ((hDer y).sub_const w.1)
  have hline (i : Fin d) (y : EVec d) :
      HasDerivAt (fun t : ℝ => H (y + t • basis i) i) (-2 * (G i y + G i (-y))) 0 := by
    have hl : HasDerivAt (fun t : ℝ => y + t • basis i) (basis i) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (basis i)).const_add y
    have hp := (hpartial i (y + (0 : ℝ) • basis i)).comp_hasDerivAt 0 hl
    have hn := (hpartial i (-(y + (0 : ℝ) • basis i))).comp_hasDerivAt 0 hl.neg
    simpa only [H, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Function.comp_def,
      Pi.sub_apply, Pi.neg_apply, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, map_neg, sub_neg_eq_add, G]
      using (hp.sub hn).const_mul (-2)
  have hdivH (ψ : EVec d → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
      (∫ y, divY y * ψ y) = -(∫ y, fderiv ℝ ψ y (H y)) := by
    have hGc (i : Fin d) : Continuous (G i) :=
      continuous_const.inner (hDc.clm_apply continuous_const)
    have hsum (y : EVec d) : (∑ i, -2 * (G i y + G i (-y))) = divY y := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, htrace, htrace]
    simpa only [hsum, basis, balance_euclidean_basis_sum] using
      balance_sum_integration_by_parts (μ := volume) basis (fun i y => H y i)
        (fun i y => -2 * (G i y + G i (-y)))
        (fun i => (PiLp.continuous_apply 2 _ i).comp hH)
        (fun i => ((hGc i).add ((hGc i).comp continuous_neg)).const_mul _) hline hp hc
  have hb : Continuous b := continuous_const.inner (translateL2_continuous_norm w.1).1
  have hD : Continuous divY := continuous_const.mul (hb.add (hb.comp continuous_neg))
  have hY : Continuous (velocityFlux h w.1) :=
    (balance_flux_continuous h).comp (continuous_id.prodMk continuous_const)
  have hdiv (ψ : EVec d → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
      (∫ y, divY y * ψ y) = -(∫ y, fderiv ℝ ψ y (velocityFlux h w.1 y)) := by
    have ha := (balance_advection_ae h w).trans (hg.mono fun x hx =>
      congrArg (vecDot (streamVelocity h x)) hx)
    have he (y : EVec d) : divY y = 2 * ∫ x, increment (⇑φ) y x *
        increment (fun x => vecDot (streamVelocity h x)
          (fun i => fderiv ℝ (⇑φ) x (basisVec i))) y x :=
      (expand a w.1 (orthogonal h w hw) y).symm.trans (congrArg (2 * ·)
        (balance_inner_ae ((balance_increment_ae w.1 y).trans (balance_increment_congr hu y))
          ((balance_increment_ae a y).trans (balance_increment_congr ha y))).2)
    have hf (y : EVec d) : velocityFlux h w.1 y = ∫ x, (increment (⇑φ) y x)^2 •
        (WithLp.toLp 2 (increment (streamVelocity h) y x) : EVec d) :=
      integral_congr_ae ((balance_increment_congr hu y).mono fun _ hx =>
        congrArg (fun t : ℝ => t^2 • _) hx)
    simp only [he, hf]
    exact balance_smooth_dictionary h φ ψ hp hc
  have hy := (sphereMean_ballMean_of_weakDivergence (by omega) r _ _ hY hD hdiv).2.2
  have hh := (sphereMean_ballMean_of_weakDivergence (by omega) r _ _ hH hD hdivH).2.2
  rw [hy, ← hh]
  have hnormal : Integrable (fun e : UnitSphere d => inner ℝ (F (r.1 • e.1)) e.1)
      (directionMeasure d) := by
    simpa only [F, currentFlux_normal] using currentNormal_integrable (by omega) j w.1 r
  simpa only [sphereMean, directionMeasure_eq_dirMeasure, H, real_inner_smul_left, F, j,
    currentFlux_normal] using Sphere.integral_odd_normal F r.1 hnormal

end

/- The smooth balance of Lemma 12.1, with the whole-space angular identity. -/

noncomputable section

open Yaglom CurrentResults Filter Homogenization MeasureTheory TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ}

private theorem continuousMean (hd : 2 ≤ d) {f : H1Pair d → UnitSphere d → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun w => sphereMean (f w) := by
  have : IsProbabilityMeasure (directionMeasure d) := directionMeasure_isProbabilityMeasure (by omega)
  let F : C(H1Pair d × UnitSphere d, ℝ) := ⟨_, hf⟩
  rw [continuous_iff_continuousAt]
  intro w
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F.curry w‖ + 1)
    (.of_forall fun v => (F.curry v).continuous.aestronglyMeasurable) ?_
    (integrable_const _) (.of_forall fun e => ?_)
  · filter_upwards [F.curry.continuous.norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖F.curry w‖))] with v hv
    exact .of_forall fun e => ((F.curry v).norm_coe_le_norm e).trans (le_of_lt hv)
  · exact (hf.comp (continuous_id.prodMk (continuous_const (y := e)))).continuousAt

def normalVelocity (h : SmoothStream d) (r : PosReal) (u : WholeL2 d) (e : UnitSphere d) :=
  inner ℝ (velocityFlux h u (r.1 • e.1)) e.1

theorem continuousVelocity (h : SmoothStream d) (r : PosReal) :
    Continuous (fun p : H1Pair d × UnitSphere d => normalVelocity h r p.1.1 p.2) := by
  have he : Continuous (fun p : H1Pair d × UnitSphere d => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  exact ((balance_flux_continuous h).comp (((continuous_const (y := r.1)).smul he).prodMk
    (continuous_fst.comp continuous_fst))).inner he

theorem continuousNormal (h : SmoothStream d) (r : PosReal) :
    Continuous (fun p : H1Pair d × UnitSphere d => normal (skew h p.1) p.1.1 r p.2) := by
  have he : Continuous (fun p : H1Pair d × UnitSphere d => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hj : Continuous (fun p : H1Pair d × UnitSphere d => skew h p.1) :=
    ((streamMultiplier h).continuous.comp (continuous_snd.comp continuous_fst)).neg
  have hy : Continuous (fun p : H1Pair d × UnitSphere d => r.1 • p.2.1) :=
    (continuous_const (y := r.1)).smul he
  have hu : Continuous (fun p : H1Pair d × UnitSphere d => p.1.1) :=
    continuous_fst.comp continuous_fst
  have hinc : Continuous (fun p : H1Pair d × UnitSphere d =>
      balanceIncrement p.1.1 (r.1 • p.2.1)) :=
    Continuous.comp (f := fun p : H1Pair d × UnitSphere d => (r.1 • p.2.1, p.1.1))
      (balance_increment_continuous (F := ℝ) (d := d)) (hy.prodMk hu)
  have hz : Continuous (fun p : H1Pair d × UnitSphere d =>
      balanceDirection p.2.1 (balanceGrad (skew h p.1))) :=
    Continuous.comp (f := fun p : H1Pair d × UnitSphere d => (p.2.1, balanceGrad (skew h p.1)))
      (balance_direction_continuous (d := d)) (he.prodMk (balance_grad_continuous.comp hj))
  exact hz.inner hinc

/-- The two spherical integrals extend jointly in the scalar and its weak gradient. -/
theorem densityFlux (hd : 2 ≤ d) (h : SmoothStream d)
    (w : H1Pair d) (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x)))
    (r : PosReal) :
    sphereMean (normalVelocity h r w.1) = -4 * sphereMean (normal (skew h w) w.1 r) := by
  obtain ⟨φ, v, hv, ha⟩ := exists_smooth_h1Pair_tendsto w hw
  have eq (n : ℕ) : sphereMean (normalVelocity h r (v n).1) =
      -4 * sphereMean (normal (skew h (v n)) (v n).1 r) := by
    obtain ⟨u, hu, hg, he⟩ := compactFlux hd h (φ n) r
    have hu' : u = v n := by
      refine Prod.ext ?_ ?_
      · apply Lp.ext
        exact ae_restrict_of_ae (hu.trans (ha n).1.symm)
      apply Lp.ext
      exact (hg.trans (ha n).2.symm).mono fun _ hx => WithLp.ofLp_injective 2 hx
    subst u
    change sphereMean (fun e => inner ℝ (velocityFlux h (v n).1 (r.1 • e.1)) e.1) = _
    exact he
  have hL : Continuous (fun v : H1Pair d => sphereMean (normalVelocity h r v.1)) :=
    continuousMean hd (continuousVelocity h r)
  have hR : Continuous (fun v : H1Pair d => -4 * sphereMean (normal (skew h v) v.1 r)) :=
    continuous_const.mul (continuousMean hd (continuousNormal h r))
  exact tendsto_nhds_unique_of_eventuallyEq (hL.continuousAt.tendsto.comp hv)
    (hR.continuousAt.tendsto.comp hv) (.of_forall eq)

theorem flux_density_normal (h : SmoothStream d) (u : WholeL2 d)
    (r : PosReal) (e : UnitSphere d) :
    Integrable (smoothFluxDensity h u r e) ∧
    (∫ x, smoothFluxDensity h u r e x) = inner ℝ (velocityFlux h u (r.1 • e.1)) e.1 := by
  let L : EVec d →L[ℝ] ℝ := (innerSL ℝ (E := EVec d)).flip e.1
  let B (x : Vec d) : EVec d := (increment (⇑u) (r.1 • e.1) x)^2 •
    WithLp.toLp 2 (increment (streamVelocity h) (r.1 • e.1) x)
  have he (x : Vec d) : L (B x) = smoothFluxDensity h u r e x := by
    dsimp only [B]
    rw [map_smul]
    change (increment (⇑u) (r.1 • e.1) x)^2 *
      inner ℝ (WithLp.toLp 2 (increment (streamVelocity h) (r.1 • e.1) x) : EVec d) e.1 = _
    rw [smoothScalar_inner_eq_vecDot, smoothFluxDensity]
    exact mul_comm _ _
  have hi := balance_flux_integrable h u (r.1 • e.1)
  exact ⟨(L.integrable_comp hi).congr (.of_forall he),
    (integral_congr_ae (.of_forall he)).symm.trans (L.integral_comp_comm hi)⟩

/-- Splitting the translated current keeps the gradient at the original point. -/
theorem normal_split (ν : PosReal) (w : H1Pair d) (j : Field d) (r : PosReal) :
    normal (ν.1 • w.2 + j) w.1 r = fun e => ν.1 * molecularPair w r e + normal j w.1 r e := by
  funext e
  have he : balanceGrad (ν.1 • w.2 + j) = ν.1 • balanceGrad w.2 + balanceGrad j := by
    apply Lp.ext
    have ha := balance_grad_ae (ν.1 • w.2 + j)
    have hb := balance_grad_ae w.2
    have hc := balance_grad_ae j
    apply ae_restrict_of_ae
    have he := Lp.coeFn_add (ν.1 • balanceGrad w.2) (balanceGrad j)
    have hf := Lp.coeFn_smul ν.1 (balanceGrad w.2)
    filter_upwards [ha, hb, hc, Lp.coeFn_add (ν.1 • w.2) j, Lp.coeFn_smul ν.1 w.2,
      ((ae_restrict_iff' MeasurableSet.univ).mp he), ((ae_restrict_iff' MeasurableSet.univ).mp hf)]
      with x ha' hb' hc' hx hy hz ht
    specialize hz trivial
    specialize ht trivial
    simp only [Pi.add_apply, Pi.smul_apply] at hx hy hz ht
    rw [ha', hx, hy, hz, ht, hb', hc']
  unfold normal molecularPair balanceDirection
  rw [he, map_add, map_smul, inner_add_left, real_inner_smul_left]

private theorem scalarAlgebra (ν r d M J B : ℝ) (hr : 0 < r)
    (hj : ν * M + J = r / d * B) :
    -4 * J / r = 4 * ν / r * M - 4 / d * B := by
  rw [show J = r / d * B - ν * M by linarith, div_eq_mul_inv (4 : ℝ) d,
    div_eq_mul_inv r d]
  field_simp
  ring

private theorem currentMean (ang : angularFluxStmt) (hd : 2 ≤ d) (h : SmoothStream d)
    (ν lam : PosReal) (f : WholeL2 d) (w : H1Pair d) (hw : IsSmoothResolvent h ν lam f w)
    (r : PosReal) :
    TranslatedBalance ν lam f w r (-4 * sphereMean (normal (skew h w) w.1 r)) := by
  obtain ⟨_, hb, hj⟩ := angularMean ang hd (resolventSource h ν lam f w hw) w hw.1 r
  have hs := currentNormal_integrable (by omega) (skew h w) w.1 r
  have hm : Integrable (molecularPair w r) (directionMeasure d) :=
    currentNormal_integrable (by omega) w.2 w.1 r
  rw [normal_split] at hj
  refine ⟨hm, hb, ?_⟩
  unfold sphereMean at hj
  rw [integral_add (hm.const_mul ν.1) hs, integral_const_mul] at hj
  exact scalarAlgebra _ _ _ _ _ _ r.2 hj

private theorem smoothMeans (hd : 2 ≤ d) (h : SmoothStream d) (w : H1Pair d) (r : PosReal) :
    Integrable (fun e => ∫ x, smoothFluxDensity h w.1 r e x) (directionMeasure d) ∧
    smoothFlux h w.1 r = sphereMean (normalVelocity h r w.1) := by
  have : IsProbabilityMeasure (directionMeasure d) := directionMeasure_isProbabilityMeasure (by omega)
  have hy : Continuous (normalVelocity h r w.1) :=
    Continuous.comp (f := fun e : UnitSphere d => (w, e)) (continuousVelocity h r)
      (continuous_const.prodMk continuous_id)
  have hdens : (fun e => ∫ x, smoothFluxDensity h w.1 r e x) = normalVelocity h r w.1 :=
    funext fun e => (flux_density_normal h w.1 r e).2
  rw [smoothFlux, hdens]
  exact ⟨hy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), rfl⟩

private theorem smoothCase (ang : angularFluxStmt) (hd : 2 ≤ d) (h : SmoothStream d)
    (ν lam : PosReal) (f : WholeL2 d) (w : H1Pair d) (hw : IsSmoothResolvent h ν lam f w)
    (r : PosReal) : TranslatedBalance ν lam f w r (smoothFlux h w.1 r) := by
  rw [(smoothMeans hd h w r).2, densityFlux hd h w hw.1]
  exact currentMean ang hd h ν lam f w hw r

/-- Lemma 12.1 for a smooth stream. The factor four comes from Remark 12.4. -/
public theorem smoothBalance (ang : angularFluxStmt) : smoothBalanceStmt := by
  intro d hd h ν lam f w hw r
  exact ⟨fun e => (flux_density_normal h w.1 r e).1, (smoothMeans hd h w r).1,
    smoothCase ang hd h ν lam f w hw r⟩

end
end SpontaneousStochasticity.Deductions.Dictionary
