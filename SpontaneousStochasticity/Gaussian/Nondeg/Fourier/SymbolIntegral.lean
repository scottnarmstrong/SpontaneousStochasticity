module

public import SpontaneousStochasticity.Gaussian.Profile.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
public import SpontaneousStochasticity.EuclideanProjection.Exhaustion
import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.Coordinates
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Angular integrals for a Gaussian shell profile

Signed coordinate symmetries diagonalize the integrated gradient symbol.
Plancherel determines its trace in the (2π)-normalized convention.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open EuclideanProjection Homogenization MeasureTheory Riesz
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {psi : Vec d → ℝ}

private theorem profile_euclidean_contDiff (hpsi : IsShellProfile d psi) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E d => (psi x.ofLp : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (hpsi.smooth.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff)

private theorem profile_euclidean_hasCompactSupport (hpsi : IsShellProfile d psi) :
    HasCompactSupport (fun x : E d => (psi x.ofLp : ℂ)) :=
  ((hasCompactSupport_shellProfile hpsi).comp_homeomorph
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ))).comp_left Complex.ofReal_zero

private def profileSchwartz (hpsi : IsShellProfile d psi) : 𝓢(E d, ℂ) :=
  (profile_euclidean_hasCompactSupport hpsi).toSchwartzMap (profile_euclidean_contDiff hpsi)

private theorem fourier_profile_norm_sq (hpsi : IsShellProfile d psi) :
    (∫ ξ : E d, ‖𝓕 (fun x : E d => (psi x.ofLp : ℂ)) ξ‖ ^ 2) =
      ∫ x, psi x ^ 2 := by
  let p := profileSchwartz hpsi
  have hn (f : 𝓢(E d, ℂ)) : (∫ ξ, ‖f ξ‖ ^ 2) = ‖f.toLp 2‖ ^ 2 := by
    have h := SchwartzMap.inner_toL2_toL2_eq f f volume
    simp only [inner_self_eq_norm_sq_to_K] at h
    have hs := (f.memLp (2 : ℝ≥0∞) volume).integrable_norm_pow (p := 2) (by decide)
    have hcast : (∫ x, (↑(‖f x‖ ^ 2) : ℂ) ∂volume) =
        (↑(∫ x, ‖f x‖ ^ 2 ∂volume) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hs
    simp only [Complex.ofReal_pow] at hcast
    exact (Complex.ofReal_injective
      ((Complex.ofReal_pow _ _).trans (h.trans hcast))).symm
  change (∫ ξ, ‖(𝓕 p) ξ‖ ^ 2) = _
  rw [hn, ← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq, ← hn]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm.measurableEmbedding]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    change ‖(psi x : ℂ)‖ ^ 2 = psi x ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])

private def profileSignedIsometry (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) :
    E d ≃ₗᵢ[ℝ] E d :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if s i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ)

private theorem profileSignedIsometry_apply (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool)
    (x : E d) (i : Fin d) :
    profileSignedIsometry σ s x i = if s (σ.symm i) then -x (σ.symm i) else x (σ.symm i) := by
  change (if s (σ.symm i) then LinearIsometryEquiv.neg ℝ
    else LinearIsometryEquiv.refl ℝ ℝ) (x (σ.symm i)) = _
  cases s (σ.symm i) <;> rfl

private theorem profile_signedIsometry (hpsi : IsShellProfile d psi)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) (x : E d) :
    psi (profileSignedIsometry σ s x).ofLp = psi x.ofLp := by
  let a : Fin d → ℝ := fun i => if s i then -1 else 1
  let R : Mat d := fun i j => if i = σ j then a j else 0
  have hR : IsSignedPermutationMatrix R :=
    ⟨σ, a, fun j => by cases h : s j <;> simp [a, h], fun _ _ => rfl⟩
  have hcoords (y : E d) : (profileSignedIsometry σ s y).ofLp = matVecMul R y.ofLp := by
    funext i
    change profileSignedIsometry σ s y i = ∑ j, R i j * y j
    rw [profileSignedIsometry_apply, Finset.sum_eq_single (σ.symm i)]
    · cases h : s (σ.symm i) <;> simp [R, a, h]
    · intro j _ hj
      have hij : i ≠ σ j := fun h => hj (σ.eq_symm_apply.mpr h.symm)
      simp [R, hij]
    · simp
  rw [hcoords]
  exact hpsi.signedPerm_invariant R hR x.ofLp

private theorem fourier_profile_signedIsometry (hpsi : IsShellProfile d psi)
    (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool) (x : E d) :
    𝓕 (fun y : E d => (psi y.ofLp : ℂ)) (profileSignedIsometry σ s x) =
      𝓕 (fun y : E d => (psi y.ofLp : ℂ)) x := by
  rw [← Real.fourier_comp_linearIsometry]
  apply congrArg (fun f : E d → ℂ => 𝓕 f x)
  funext y
  exact congrArg Complex.ofReal (profile_signedIsometry hpsi σ s y)

private theorem profile_neg_eq (hpsi : IsShellProfile d psi) (x : Vec d) :
    psi (-x) = psi x := by
  have he : (profileSignedIsometry (Equiv.refl _) (fun _ => true) (WithLp.toLp 2 x)).ofLp =
      -x := by
    funext i
    exact profileSignedIsometry_apply (Equiv.refl _) (fun _ => true) (WithLp.toLp 2 x) i
  rw [← he]
  exact profile_signedIsometry hpsi _ _ _

private def profileSymbolWeight (psi : Vec d → ℝ) (i j : Fin d) (ξ : E d) : ℝ :=
  ξ i * ξ j / ‖ξ‖ ^ 2 * ‖𝓕 (fun y : E d => (psi y.ofLp : ℂ)) ξ‖ ^ 2

private theorem integrable_profileSymbolWeight (hpsi : IsShellProfile d psi) (i j : Fin d) :
    Integrable (profileSymbolWeight psi i j) := by
  let p := 𝓕 (profileSchwartz hpsi)
  have hc : Continuous (fun ξ : E d => ‖𝓕 (fun y : E d => (psi y.ofLp : ℂ)) ξ‖ ^ 2) :=
    p.continuous.norm.pow 2
  apply ((p.memLp 2 volume).integrable_norm_pow (p := 2) (by decide)).mono'
  · unfold profileSymbolWeight
    exact ((by fun_prop : Measurable (fun ξ : E d => ξ i * ξ j / ‖ξ‖ ^ 2)).mul
      hc.measurable).aestronglyMeasurable
  · filter_upwards with ξ
    have hcoord (k : Fin d) : |ξ k| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ k
    have hmul := mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (norm_nonneg ξ)
    have hbound : |ξ i * ξ j / ‖ξ‖ ^ 2| ≤ 1 := by
      by_cases h : ξ = 0
      · simp [h]
      · rw [abs_div, abs_of_nonneg (sq_nonneg ‖ξ‖), div_le_iff₀ (sq_pos_of_ne_zero
          (norm_ne_zero_iff.mpr h)), one_mul, abs_mul, pow_two]
        exact hmul
    change ‖ξ i * ξ j / ‖ξ‖ ^ 2 * ‖p ξ‖ ^ 2‖ ≤ ‖p ξ‖ ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖p ξ‖)]
    exact mul_le_of_le_one_left (sq_nonneg _) hbound

private theorem integral_profileSymbolWeight_offDiagonal (hpsi : IsShellProfile d psi)
    {i j : Fin d} (hij : i ≠ j) : ∫ ξ, profileSymbolWeight psi i j ξ = 0 := by
  classical
  let s : Fin d → Bool := fun k => decide (k = i)
  let A := profileSignedIsometry (Equiv.refl _) s
  have h := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    (profileSymbolWeight psi i j)
  have he (ξ : E d) : profileSymbolWeight psi i j (A ξ) = -profileSymbolWeight psi i j ξ := by
    have hj : j ≠ i := Ne.symm hij
    simp [profileSymbolWeight, A, profileSignedIsometry_apply, s, hj,
      fourier_profile_signedIsometry hpsi, neg_mul, neg_div]
  simp_rw [he, integral_neg] at h
  linarith

private theorem integral_profileSymbolWeight_diagonal (hpsi : IsShellProfile d psi)
    (i j : Fin d) : (∫ ξ, profileSymbolWeight psi i i ξ) = ∫ ξ, profileSymbolWeight psi j j ξ := by
  classical
  let σ : Equiv.Perm (Fin d) := Equiv.swap i j
  let A := profileSignedIsometry σ (fun _ => false)
  have h := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    (profileSymbolWeight psi i i)
  have he (ξ : E d) : profileSymbolWeight psi i i (A ξ) = profileSymbolWeight psi j j ξ := by
    simp [profileSymbolWeight, A, σ, profileSignedIsometry_apply,
      fourier_profile_signedIsometry hpsi]
  simpa only [he] using h.symm

/-- The diagonal of the integrated symbol is the profile's squared norm divided by the
dimension, and the off-diagonal entries vanish. The Fourier convention uses (2π). -/
theorem integral_symbol_profile (hpsi : IsShellProfile d psi) (i j : Fin d) :
    (∫ ξ : EuclideanSpace ℝ (Fin d),
      ξ i * ξ j / ‖ξ‖ ^ 2 * ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (psi x.ofLp : ℂ)) ξ‖ ^ 2) =
      if i = j then (∫ x, psi x ^ 2) / (d : ℝ) else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte]
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    let : NeZero d := ⟨hd.ne'⟩
    change (∫ ξ, profileSymbolWeight psi i i ξ) = _
    have htrace : (∑ j : Fin d, ∫ ξ, profileSymbolWeight psi j j ξ) = ∫ x, psi x ^ 2 := by
      rw [← integral_finsetSum _ (fun j _ => integrable_profileSymbolWeight hpsi j j),
        ← fourier_profile_norm_sq hpsi]
      apply integral_congr_ae
      filter_upwards [(volume : Measure (E d)).ae_ne 0] with ξ hξ
      simp only [profileSymbolWeight, ← Finset.sum_mul, ← Finset.sum_div, ← pow_two,
        ← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)), one_mul]
    simp_rw [integral_profileSymbolWeight_diagonal hpsi _ i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htrace
    exact (eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')).2 (by simpa only [mul_comm] using htrace)
  · simp only [hij, ↓reduceIte]
    exact integral_profileSymbolWeight_offDiagonal hpsi hij

private theorem memLp_reflectedProfileVector (hpsi : IsShellProfile d psi) (c : HilbertVec d) :
    MemLp (fun x => psi (-x) • c) 2 volume := by
  simp only [profile_neg_eq hpsi]
  exact (ContinuousLinearMap.id ℝ ℝ |>.smulRight c).comp_memLp' (memLp_shellProfile hpsi)

/-- The input field with spatial profile `ψ(-·)` and constant vector coefficient. -/
def reflectedProfileVector (hpsi : IsShellProfile d psi) (c : HilbertVec d) : SpatialVectorL2 d :=
  (memLp_reflectedProfileVector hpsi c).toLp _

theorem ae_reflectedProfileVector (hpsi : IsShellProfile d psi) (c : HilbertVec d) :
    reflectedProfileVector hpsi c =ᵐ[volume] fun x => psi (-x) • c :=
  (memLp_reflectedProfileVector hpsi c).coeFn_toLp

private theorem ae_fourier_reflectedProfileVector
    (coord : Fin d → SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d)
    (hC : ∀ i F, (⇑(coord i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ))
    (hpsi : IsShellProfile d psi)
    (c : HilbertVec d) (i : Fin d) :
    (𝓕 (coord i (reflectedProfileVector hpsi c)) : ProjectionComplexL2 d) =ᵐ[volume]
      fun ξ => (c i : ℂ) * (𝓕 (profileSchwartz hpsi)) ξ := by
  let p := profileSchwartz hpsi
  have h : coord i (reflectedProfileVector hpsi c) =
      (c i : ℂ) • p.toLp 2 := by
    apply Lp.ext
    filter_upwards [hC i (reflectedProfileVector hpsi c),
      (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
        (ae_reflectedProfileVector hpsi c), Lp.coeFn_smul (c i : ℂ) (p.toLp 2),
      p.coeFn_toLp 2] with ξ h₁ h₂ h₃ h₄
    change reflectedProfileVector hpsi c ξ.ofLp = psi (-ξ.ofLp) • c at h₂
    rw [h₁, h₂, h₃]
    change (↑(psi (-ξ.ofLp) * c i) : ℂ) = (c i : ℂ) * (p.toLp 2) ξ
    rw [h₄, profile_neg_eq hpsi, Complex.ofReal_mul, mul_comm]
    rfl
  have hm := (Lp.fourierTransformₗᵢ (E d) ℂ).map_smul (c i : ℂ) (p.toLp 2)
  change 𝓕 ((c i : ℂ) • p.toLp 2) = (c i : ℂ) • 𝓕 (p.toLp 2) at hm
  rw [h, hm, SchwartzMap.toLp_fourier_eq]
  filter_upwards [Lp.coeFn_smul (c i : ℂ) ((𝓕 p).toLp 2), (𝓕 p).coeFn_toLp 2] with ξ h₁ h₂
  rw [h₁]
  exact congrArg ((c i : ℂ) * ·) h₂

private theorem inner_eq_sum_fourierCoordinates
    (coord : Fin d → SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d)
    (hC : ∀ i F, (⇑(coord i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ))
    (f g : SpatialVectorL2 d) :
    inner ℝ f g =
      (∑ i : Fin d, inner ℂ (𝓕 (coord i f) : ProjectionComplexL2 d)
        (𝓕 (coord i g))).re := by
  rw [← rieszRealVector_complexCoordinate g, inner_rieszRealVector]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Lp.inner_fourier_eq, rieszRealVector_complexCoordinate]
  let T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ WithLp.ofLp
    (PiLp.volume_preserving_ofLp (Fin d))
  have hT (w : SpatialVectorL2 d) : T (rieszComplexCoordinate i w) =
      coord i w := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (rieszComplexCoordinate i w)
      (PiLp.volume_preserving_ofLp (Fin d)), hC i w,
      (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
        (ae_rieszComplexCoordinate i w)] with ξ h₁ h₂ h₃
    exact h₁.trans (h₃.trans h₂.symm)
  rw [← hT f, ← hT g]
  exact (T.inner_map_map (rieszComplexCoordinate i f) (rieszComplexCoordinate i g)).symm

private theorem re_inner_projectedProfileCoordinate
    (coord : Fin d → SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d)
    (hC : ∀ i F, (⇑(coord i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ))
    (hd : 2 ≤ d) (hpsi : IsShellProfile d psi)
    (c : HilbertVec d) (i : Fin d) :
    (inner ℂ (𝓕 (coord i (reflectedProfileVector hpsi c)) : ProjectionComplexL2 d)
      (𝓕 (coord i
        (euclideanGradientProjection d (reflectedProfileVector hpsi c))))).re =
      ∑ j : Fin d, (c i * c j) * ∫ ξ, profileSymbolWeight psi i j ξ := by
  let f := reflectedProfileVector hpsi c
  let A (j : Fin d) := 𝓕 (coord j f)
  let B (j : Fin d) := 𝓕 (coord j (euclideanGradientProjection d f))
  let p := 𝓕 (profileSchwartz hpsi)
  change (inner ℂ (A i) (B i)).re = _
  rw [L2.inner_def]
  have hre := integral_re (L2.integrable_inner (𝕜 := ℂ) (A i) (B i))
  change (∫ ξ, (inner ℂ (A i ξ) (B i ξ)).re ∂volume) =
    (∫ ξ, inner ℂ (A i ξ) (B i ξ) ∂volume).re at hre
  rw [← hre]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ =>
    (integrable_profileSymbolWeight hpsi i j).const_mul (c i * c j))]
  apply integral_congr_ae
  filter_upwards [gaussianProjection_fourier_of_coordinateMap coord hC hd f,
    ae_all_iff.2 (ae_fourier_reflectedProfileVector coord hC hpsi c)] with ξ hmult hA
  change (inner ℂ (A i ξ) (B i ξ)).re = ∑ j, (c i * c j) * profileSymbolWeight psi i j ξ
  rw [show B i ξ = ∑ j, (euclideanGradientSymbol ξ i j : ℂ) * A j ξ from hmult i,
    RCLike.inner_apply, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (((euclideanGradientSymbol ξ i j : ℂ) * A j ξ) * conj (A i ξ)).re = _
  rw [show A j ξ = (c j : ℂ) * p ξ from hA j, show A i ξ = (c i : ℂ) * p ξ from hA i]
  simp only [map_mul, Complex.conj_ofReal, profileSymbolWeight, euclideanGradientSymbol]
  have hp : p ξ * conj (p ξ) = (↑(‖p ξ‖ ^ 2) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod :
      (↑(ξ i * ξ j / ‖ξ‖ ^ 2) : ℂ) * ((c j : ℂ) * p ξ) * ((c i : ℂ) * conj (p ξ)) =
        ((c i : ℂ) * (c j : ℂ)) * (↑(ξ i * ξ j / ‖ξ‖ ^ 2) : ℂ) * (p ξ * conj (p ξ)) := by ring
  rw [hprod, hp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_assoc]
  rfl

/-- The squared norm of the projected forcing is the squared profile norm times
the Euclidean squared norm of its constant vector coefficient divided by the dimension. -/
theorem norm_sq_euclideanGradientProjection_profile (hd : 2 ≤ d)
    (hpsi : IsShellProfile d psi) (c : HilbertVec d) :
    ‖euclideanGradientProjection d (reflectedProfileVector hpsi c)‖ ^ 2 =
      ‖c‖ ^ 2 * (∫ x, psi x ^ 2) / (d : ℝ) := by
  classical
  let f := reflectedProfileVector hpsi c
  let coord : Fin d → SpatialVectorL2 d →L[ℝ] ProjectionComplexL2 d := fun i =>
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ WithLp.ofLp
      (PiLp.volume_preserving_ofLp (Fin d))).toContinuousLinearMap.comp (rieszComplexCoordinate i)
  have hC : ∀ i F, (⇑(coord i F)) =ᵐ[volume] fun ξ => (F ξ.ofLp i : ℂ) :=
    ae_gaussian_fourierCoordinatePullback
  let K := (euclideanGradientSpace d : Submodule ℝ (SpatialVectorL2 d))
  let P := euclideanGradientProjection d f
  change ‖P‖ ^ 2 = _
  have horth := K.starProjection_inner_eq_zero f (K.starProjection f) (K.starProjection_apply_mem f)
  change inner ℝ (f - P) P = 0 at horth
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at horth
  rw [← horth, inner_eq_sum_fourierCoordinates coord hC]
  change Complex.reCLM (∑ i, inner ℂ (𝓕 (coord i (reflectedProfileVector hpsi c)))
    (𝓕 (coord i
      (euclideanGradientProjection d (reflectedProfileVector hpsi c))))) = _
  rw [map_sum]
  simp only [Complex.reCLM_apply, re_inner_projectedProfileCoordinate coord hC hd hpsi]
  have hsum (i : Fin d) : (∑ j, (c i * c j) * ∫ ξ, profileSymbolWeight psi i j ξ) =
      (c i) ^ 2 * ((∫ x, psi x ^ 2) / (d : ℝ)) := by
    rw [Finset.sum_eq_single i]
    · rw [show (∫ ξ, profileSymbolWeight psi i i ξ) = (∫ x, psi x ^ 2) / (d : ℝ) by
        simpa only [profileSymbolWeight, ↓reduceIte] using integral_symbol_profile hpsi i i, pow_two]
    · intro j _ hj
      rw [integral_profileSymbolWeight_offDiagonal hpsi (Ne.symm hj), mul_zero]
    · simp
  simp_rw [hsum, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, mul_div_assoc]

end

end SpontaneousStochasticity.Gaussian
