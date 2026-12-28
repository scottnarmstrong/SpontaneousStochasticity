module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.StreamVelocity
public import Mathlib.Analysis.Distribution.TestFunction
public import SpontaneousStochasticity.Statements.Defs.Yaglom.Increment
import SpontaneousStochasticity.Yaglom.SmoothBalance.DivergenceTest
import SpontaneousStochasticity.Yaglom.SmoothScalar.Variational
import SpontaneousStochasticity.Yaglom.SmoothScalar.Velocity
import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Statements.Defs.Yaglom.IsSmoothResolvent
import SpontaneousStochasticity.Statements.Defs.Yaglom.StreamVelocity
import SpontaneousStochasticity.Yaglom.SmoothScalar.Multiplier
import SpontaneousStochasticity.Yaglom.Translation.Fourier
import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.BesselMollification
import SpontaneousStochasticity.Domain.Close.MollifiedTests
import Mathlib.Analysis.SpecificLimits.Basic
import SpontaneousStochasticity.Yaglom.Translation.L2
import SpontaneousStochasticity.Yaglom.Translation.Derivative
import SpontaneousStochasticity.Yaglom.Translation.Density
import Homogenization.CoarseGraining.ThetaEllipticity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import SpontaneousStochasticity.Energyform.WeakOperators
import Homogenization.Sobolev.H1.BasicLemmas
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The two-point flux identity on compactly supported smooth scalars. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions

variable {d : ℕ}

private noncomputable def gradient (u : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => fderiv ℝ u x (basisVec i)

private theorem gradient_contDiff {u : Vec d → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (gradient u) := by
  apply contDiff_pi.mpr
  intro i
  exact (hu.fderiv_right (by simp)).clm_apply contDiff_const

private theorem basis_sum (v : Vec d) : (∑ i, v i • basisVec i) = v := by
  funext j
  simp [basisVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

theorem balance_euclidean_basis_sum (v : EVec d) :
    (∑ i, v i • (WithLp.toLp 2 (basisVec i) : EVec d)) = v := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  apply e.injective
  simp only [map_sum, map_smul]
  exact basis_sum (WithLp.ofLp v)

private theorem smooth_increment_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Vec d → F} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : EVec d × Vec d => increment u p.1 p.2) := by
  exact (hu.comp (contDiff_snd.add (PiLp.contDiff_ofLp.comp contDiff_fst))).sub
    (hu.comp contDiff_snd)

private theorem hasDerivAt_increment_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Vec d → F} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x : Vec d) (y z : EVec d) :
    HasDerivAt (fun t : ℝ => increment u (y + t • z) x)
      (fderiv ℝ u (x + WithLp.ofLp y) (WithLp.ofLp z)) 0 := by
  have ht : HasDerivAt (fun t : ℝ => x + WithLp.ofLp y + t • WithLp.ofLp z) (WithLp.ofLp z) 0 :=
    (by simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.ofLp z)).const_add (x + WithLp.ofLp y))
  have hs : HasDerivAt (fun t : ℝ => u (x + WithLp.ofLp y + t • WithLp.ofLp z))
      (fderiv ℝ u (x + WithLp.ofLp y) (WithLp.ofLp z)) 0 := by
    have hu' := (hu.differentiable (by simp) (x + WithLp.ofLp y + (0 : ℝ) • WithLp.ofLp z)).hasFDerivAt
    simpa only [zero_smul, add_zero, Function.comp_def] using hu'.comp_hasDerivAt 0 ht
  have he (t : ℝ) : x + WithLp.ofLp (y + t • z) = x + WithLp.ofLp y + t • WithLp.ofLp z :=
    add_assoc _ _ _ |>.symm
  simpa only [increment, he] using hs.sub_const (u x)

private theorem hasDerivAt_increment_right {u : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x z : Vec d) (y : EVec d) :
    HasDerivAt (fun t : ℝ => increment u y (x + t • z))
      (fderiv ℝ u (x + WithLp.ofLp y) z - fderiv ℝ u x z) 0 := by
  let a := WithLp.ofLp y
  have helper (p : Vec d) : HasDerivAt (fun t : ℝ => u (p + t • z)) (fderiv ℝ u p z) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p + t • z) z 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add p
    have hu' := (hu.differentiable (by simp) (p + (0 : ℝ) • z)).hasFDerivAt
    simpa only [zero_smul, add_zero, Function.comp_def] using hu'.comp_hasDerivAt 0 hl
  have he (t : ℝ) : x + t • z + a = x + a + t • z := add_right_comm _ _ _
  have hfun : (fun t : ℝ => increment u y (x + t • z)) =
      (fun t : ℝ => u (x + a + t • z)) - (fun t : ℝ => u (x + t • z)) := by
    funext t
    change u (x + t • z + a) - u (x + t • z) = u (x + a + t • z) - u (x + t • z)
    rw [he]
  rw [hfun]
  exact (helper (x + a)).sub (helper x)

private theorem compact_kernel {K : Set (EVec d)} (hK : IsCompact K)
    {u : Vec d → ℝ} (hu : HasCompactSupport u) {f : EVec d × Vec d → ℝ}
    (hzero : ∀ p, p.1 ∉ K ∨ increment u p.1 p.2 = 0 → f p = 0) :
    HasCompactSupport f := by
  let S := tsupport u
  let L : Vec d × EVec d → Vec d := fun p => p.1 - WithLp.ofLp p.2
  have hL : Continuous L :=
    continuous_fst.sub ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  let X := S ∪ L '' (S ×ˢ K)
  have hX : IsCompact X := hu.union ((hu.prod hK).image hL)
  refine (hK.prod hX).of_isClosed_subset isClosed_closure (closure_minimal ?_ (hK.prod hX).isClosed)
  intro p hp
  have hy : p.1 ∈ K := by
    by_contra hn
    exact hp (hzero p (Or.inl hn))
  refine ⟨hy, ?_⟩
  by_contra hn
  have h1 : p.2 ∉ S := fun hs => hn (Or.inl hs)
  have h2 : p.2 + WithLp.ofLp p.1 ∉ S := fun hs =>
    hn (Or.inr ⟨(p.2 + WithLp.ofLp p.1, p.1), ⟨hs, hy⟩, add_sub_cancel_right _ _⟩)
  exact hp (hzero p (Or.inr (by
    simp only [increment, image_eq_zero_of_notMem_tsupport h1,
      image_eq_zero_of_notMem_tsupport h2, sub_zero])))

private noncomputable def kernel (v : Vec d → Vec d) (u : Vec d → ℝ)
    (y : EVec d) (x : Vec d) : EVec d :=
  (increment u y x)^2 • WithLp.toLp 2 (increment v y x)

private noncomputable def kernelDiv (v : Vec d → Vec d) (u : Vec d → ℝ)
    (y : EVec d) (x : Vec d) : ℝ :=
  2 * increment u y x * vecDot (increment v y x) (gradient u (x + WithLp.ofLp y))

private theorem kernel_weakDivergence_at (v : Vec d → Vec d) (u : Vec d → ℝ)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hdiv : ∀ x, (∑ i, fderiv ℝ (fun z => v z i) x (basisVec i)) = 0)
    (x : Vec d) {ψ : EVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∫ y, kernelDiv v u y x * ψ y) = -(∫ y, fderiv ℝ ψ y (kernel v u y x)) := by
  let b (i : Fin d) : EVec d := WithLp.toLp 2 (basisVec i)
  let F (i : Fin d) (y : EVec d) := (increment u y x)^2 * increment (fun z => v z i) y x
  let G (i : Fin d) (y : EVec d) :=
    2 * increment u y x * gradient u (x + WithLp.ofLp y) i * increment (fun z => v z i) y x +
      (increment u y x)^2 * fderiv ℝ (fun z => v z i) (x + WithLp.ofLp y) (basisVec i)
  have hv_i (i : Fin d) := contDiff_pi.mp hv i
  have hcu := (smooth_increment_contDiff hu).continuous.comp (Continuous.prodMk_left x)
  have hcv (i : Fin d) := (smooth_increment_contDiff (hv_i i)).continuous.comp (Continuous.prodMk_left x)
  have hshift : Continuous (fun y : EVec d => x + WithLp.ofLp y) :=
    continuous_const.add (PiLp.continuous_ofLp 2 _)
  have hF (i : Fin d) : Continuous (F i) := (hcu.pow 2).mul (hcv i)
  have hG (i : Fin d) : Continuous (G i) := by
    have hg := ((contDiff_pi.mp (gradient_contDiff hu) i).continuous.comp hshift)
    have hd := (((hv_i i).continuous_fderiv (by simp)).comp hshift).clm_apply
      (continuous_const (y := basisVec i))
    exact (((continuous_const.mul hcu).mul hg).mul (hcv i)).add ((hcu.pow 2).mul hd)
  have hd (i : Fin d) (y : EVec d) :
      HasDerivAt (fun t : ℝ => F i (y + t • b i)) (G i y) 0 := by
    convert ((hasDerivAt_increment_left hu x y (b i)).pow 2).mul
      (hasDerivAt_increment_left (hv_i i) x y (b i)) using 1
    simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, G, gradient, b]
  have hsumF (y : EVec d) : (∑ i, F i y • b i) = kernel v u y x :=
    balance_euclidean_basis_sum (kernel v u y x)
  have hsumG (y : EVec d) : (∑ i, G i y) = kernelDiv v u y x := by
    simp only [G, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hdiv, mul_zero, add_zero]
    simp only [kernelDiv, vecDot, increment, Pi.sub_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [hsumF, hsumG] using balance_sum_integration_by_parts b F G hF hG hd hψ hc

private theorem transport_integral_zero (v : Vec d → Vec d) {s : Vec d → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hs : ContDiff ℝ (⊤ : ℕ∞) s) (hsc : HasCompactSupport s)
    (hdiv : ∀ x, (∑ i, fderiv ℝ (fun z => v z i) x (basisVec i)) = 0) :
    (∫ x, vecDot (v x) (gradient s x)) = 0 := by
  let F (i : Fin d) (x : Vec d) := v x i
  let G (i : Fin d) (x : Vec d) := fderiv ℝ (F i) x (basisVec i)
  have hF (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (F i) := contDiff_pi.mp hv i
  have hG (i : Fin d) : Continuous (G i) :=
    ((hF i).continuous_fderiv (by simp)).clm_apply continuous_const
  have h := balance_sum_integration_by_parts (μ := (volume : Measure (Vec d)))
    basisVec F G (fun i => (hF i).continuous) hG
    (fun i x => (hF i).differentiable (by simp) x |>.hasFDerivAt.hasLineDerivAt (basisVec i))
    hs hsc
  have he (x : Vec d) : (fderiv ℝ s x) (∑ i, F i x • basisVec i) = vecDot (v x) (gradient s x) := by
    simp only [map_sum, map_smul, smul_eq_mul, vecDot, gradient, F]
  simp only [he, show ∀ x, (∑ i, G i x) = 0 from hdiv, zero_mul, integral_zero] at h
  exact neg_eq_zero.mp h.symm

private theorem kernelDiv_integral (v : Vec d → Vec d) (u : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hdiv : ∀ x, (∑ i, fderiv ℝ (fun z => v z i) x (basisVec i)) = 0)
    (y : EVec d) :
    (∫ x, kernelDiv v u y x) =
      2 * ∫ x, increment (⇑u) y x * increment (fun z => vecDot (v z) (gradient u z)) y x := by
  let τ := increment (⇑u) y
  let s := fun x => (τ x)^2
  let e : Vec d ≃ₜ Vec d := Homeomorph.addRight (WithLp.ofLp y)
  have hτ : ContDiff ℝ (⊤ : ℕ∞) τ :=
    (u.contDiff.comp (contDiff_id.add contDiff_const)).sub u.contDiff
  have hτc : HasCompactSupport τ := (u.hasCompactSupport.comp_homeomorph e).sub u.hasCompactSupport
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := hτ.pow 2
  have hsc : HasCompactSupport s := by
    simpa only [s, pow_two, Pi.mul_def] using (hτc.mul_right (f' := τ))
  have hgrad (x : Vec d) (i : Fin d) :
      gradient s x i = 2 * τ x * (gradient u (x + WithLp.ofLp y) i - gradient u x i) := by
    have h := (hasDerivAt_increment_right u.contDiff x (basisVec i) y).pow 2
    have h' := (hs.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (basisVec i)
    simpa only [s, τ, gradient, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_smul, add_zero]
      using h'.unique h
  have he (x : Vec d) : (2 * (τ x * increment (fun z => vecDot (v z) (gradient u z)) y x)) =
      kernelDiv v u y x + vecDot (v x) (gradient s x) := by
    simp only [kernelDiv, τ, increment, vecDot, Pi.sub_apply, hgrad]
    rw [← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hi (x : Fin d) : Continuous (fun z : Vec d => gradient u z x) := by
    exact (contDiff_pi.mp (gradient_contDiff u.contDiff) x).continuous
  have ha : Continuous (fun z : Vec d => vecDot (v z) (gradient u z)) := by
    simp only [vecDot]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv.continuous).mul (hi i)
  have hI : Integrable (fun x => 2 * (τ x * increment (fun z => vecDot (v z) (gradient u z)) y x)) :=
    (continuous_const.mul (hτ.continuous.mul ((ha.comp
      (continuous_id.add continuous_const)).sub ha))).integrable_of_hasCompactSupport
      (hτc.mul_right.mul_left)
  have hJ : Integrable (fun x => vecDot (v x) (gradient s x)) := by
    simp only [vecDot]
    exact integrable_finsetSum _ fun i _ =>
      (((continuous_apply i).comp hv.continuous).mul
        (contDiff_pi.mp (gradient_contDiff hs) i).continuous).integrable_of_hasCompactSupport
        (hsc.fderiv_apply (𝕜 := ℝ) (basisVec i)).mul_left
  have hK : Integrable (kernelDiv v u y) := by
    refine (hI.sub hJ).congr (.of_forall fun x => ?_)
    rw [Pi.sub_apply, he, add_sub_cancel_right]
  have h := integral_congr_ae (μ := (volume : Measure (Vec d))) (Filter.Eventually.of_forall he)
  rw [integral_const_mul, integral_add hK hJ, transport_integral_zero v hv hs hsc hdiv,
    add_zero] at h
  exact h.symm

/-- Weak divergence of the two-point flux for a compact smooth scalar. -/
theorem balance_smooth_dictionary (h : SmoothStream d) (u : 𝓓((⊤ : Opens (Vec d)), ℝ))
    (ψ : EVec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    (∫ y, (2 * ∫ x, increment (⇑u) y x * increment (fun z => vecDot (streamVelocity h z)
      (fun i => fderiv ℝ (⇑u) z (basisVec i))) y x) * ψ y) =
      -(∫ y, fderiv ℝ ψ y (∫ x, (increment (⇑u) y x)^2 •
        (WithLp.toLp 2 (increment (streamVelocity h) y x) : EVec d))) := by
  obtain ⟨hv, _, hdiv⟩ := streamVelocity_smooth_compact_divergence_free h
  let v := streamVelocity h
  let L := fun (y : EVec d) (x : Vec d) => kernelDiv v u y x * ψ y
  let R := fun (y : EVec d) (x : Vec d) => fderiv ℝ ψ y (kernel v u y x)
  have hL : Continuous (Function.uncurry L) := by
    have hτ := (smooth_increment_contDiff u.contDiff).continuous
    have hshift : Continuous (fun p : EVec d × Vec d => p.2 + WithLp.ofLp p.1) :=
      continuous_snd.add ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    have hg := (gradient_contDiff u.contDiff).continuous.comp hshift
    have hd := (smooth_increment_contDiff hv).continuous
    change Continuous (fun p : EVec d × Vec d =>
      2 * increment (⇑u) p.1 p.2 * vecDot (increment v p.1 p.2)
        (gradient u (p.2 + WithLp.ofLp p.1)) * ψ p.1)
    have hdot : Continuous (fun p : EVec d × Vec d =>
        vecDot (increment v p.1 p.2) (gradient u (p.2 + WithLp.ofLp p.1))) := by
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hd).mul ((continuous_apply i).comp hg)
    exact ((continuous_const.mul hτ).mul hdot).mul (hψ.continuous.comp continuous_fst)
  have hKernel : Continuous (fun p : EVec d × Vec d => kernel v u p.1 p.2) :=
    ((smooth_increment_contDiff u.contDiff).continuous.pow 2).smul
      ((PiLp.continuous_toLp 2 _).comp (smooth_increment_contDiff hv).continuous)
  have hR : Continuous (Function.uncurry R) :=
    ((hψ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply hKernel
  have hLc : HasCompactSupport (Function.uncurry L) := by
    refine compact_kernel hc u.hasCompactSupport fun p hp => ?_
    change kernelDiv v u p.1 p.2 * ψ p.1 = 0
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
    · simp [kernelDiv, hp]
  have hc' : HasCompactSupport (fderiv ℝ ψ) := hc.fderiv (𝕜 := ℝ)
  have hRc : HasCompactSupport (Function.uncurry R) := by
    refine compact_kernel hc' u.hasCompactSupport fun p hp => ?_
    change fderiv ℝ ψ p.1 (kernel v u p.1 p.2) = 0
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_apply]
    · simp [kernel, hp]
  have hKi (y : EVec d) : Integrable (kernel v u y) := by
    let e : Vec d ≃ₜ Vec d := Homeomorph.addRight (WithLp.ofLp y)
    have hτc : HasCompactSupport (increment (⇑u) y) :=
      (u.hasCompactSupport.comp_homeomorph e).sub u.hasCompactSupport
    have hkc : HasCompactSupport (kernel v u y) := by
      apply hτc.mono
      intro x hx hz
      exact hx (by simp [kernel, hz])
    exact (hKernel.comp (Continuous.prodMk_right y)).integrable_of_hasCompactSupport hkc
  calc
    _ = ∫ y, ∫ x, L y x := by
      congr 1 with y
      change (2 * ∫ x, increment (⇑u) y x *
        increment (fun z => vecDot (v z) (gradient u z)) y x) * ψ y = _
      rw [← kernelDiv_integral v u hv hdiv y, ← integral_mul_const]
    _ = ∫ x, ∫ y, L y x := integral_integral_swap_of_hasCompactSupport hL hLc
    _ = -(∫ x, ∫ y, R y x) := by
      rw [← integral_neg]
      congr 1 with x
      exact kernel_weakDivergence_at v u hv u.contDiff hdiv x hψ hc
    _ = -(∫ y, ∫ x, R y x) := congrArg Neg.neg
      (integral_integral_swap_of_hasCompactSupport hR hRc).symm
    _ = _ := by
      congr 2 with y
      exact (fderiv ℝ ψ y).integral_comp_comm (hKi y)

end SpontaneousStochasticity.Yaglom
