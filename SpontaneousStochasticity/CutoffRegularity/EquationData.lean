module

public import SpontaneousStochasticity.Holdercut.Finite
public import Algsuperdiff.Section4.Support.ClassicalGradient
import SpontaneousStochasticity.ABKHomogenization.Forcing
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderInterior
import Algsuperdiff.Section4.Provider.Holder.OscillationFamily
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Forcing and smooth boundary data in the ABK estimates -/

public section

namespace SpontaneousStochasticity.CutoffRegularity

open Homogenization Homogenization.Book.Ch02 MeasureTheory Set
open SpontaneousStochasticity.Holdercut
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The conversion from the paper's Euclidean load seminorm to ABK's
product-norm seminorm is dimensional. -/
theorem cutoff_halfHolder_of_euclidean {Q : Set (Vec d)} {g : Vec d → Vec d}
    (hg : holdercutDataSeminorm Q g < ∞) :
    HolderSeminormBoundOn Q (1 / 2)
      (Real.sqrt (Real.sqrt d) * (holdercutDataSeminorm Q g).toReal) g := by
  apply ABKHomogenization.abk_halfHolderBound_of_euclidean ENNReal.toReal_nonneg
  intro x hx z hz
  by_cases he : x = z
  · subst z
    simp [vecNorm]
  have hpos : 0 < euclideanDist x z := by
    rw [euclideanDist_eq_norm_sub_ofVec, norm_pos_iff, sub_ne_zero]
    exact fun h => he (by simpa only [HilbertVec.toVec_ofVec] using congrArg HilbertVec.toVec h)
  have hle : ENNReal.ofReal (euclideanDist (g x) (g z) /
        euclideanDist x z ^ (1 / 2 : ℝ)) ≤ holdercutDataSeminorm Q g :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le he le_rfl))))
  have hreal := ENNReal.toReal_mono hg.ne hle
  rw [ENNReal.toReal_ofReal (div_nonneg (euclideanDist_nonneg _ _) (by positivity))] at hreal
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).mp hreal
  rw [euclideanDist_eq_norm_sub_ofVec, euclideanDist_eq_norm_sub_ofVec, ← Real.sqrt_eq_rpow] at hh
  exact hh

private theorem cutoff_smooth_gradient_data {m : ℤ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    let Q := openCubeSet (originCube d m)
    let h := H1Function.ofContDiffOnIsOpenBoundedConvexDomain
      (isOpenBoundedConvexDomain_openCubeSet (originCube d m)) (hf.of_le (by simp))
    ∃ Kh : ℝ, 0 ≤ Kh ∧
      HolderSeminormBoundOn Q (1 / 2) Kh h.grad ∧
      (∀ x ∈ Q, ‖h.grad x‖ ≤ Real.rpow 3 ((m : ℝ) / 2) * Kh) ∧
      HasGradientOn Q h.toFun h.grad := by
  intro Q h
  have hform (x : Vec d) (i : Fin d) : h.grad x i = fderiv ℝ f x (basisVec i) := rfl
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : ContDiff ℝ 1 h.grad := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ 1 (fun x => h.grad x i)
    simp only [hform]
    exact (hf.of_le (m := 2) (by simp)).contDiff_fderiv_apply (by norm_num)
      |>.comp (contDiff_id.prodMk contDiff_const)
  have hQb : Bornology.IsBounded Q := isBounded_openCubeSet _
  have hcompact := hQb.isCompact_closure
  obtain ⟨A, hA⟩ := hcompact.exists_bound_of_continuousOn
    (hg1.continuous_fderiv (by norm_num)).continuousOn
  let L : ℝ≥0 := ⟨max 0 A, le_max_left _ _⟩
  have hlip : LipschitzOnWith L h.grad Q := by
    refine (convex_openCubeSet _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hg1.differentiable (by norm_num) x) ?_
    intro x hx
    exact (hA x (subset_closure hx)).trans (le_max_right _ _)
  obtain ⟨D, hD⟩ := (Metric.isBounded_iff.mp hQb)
  have hhold := Schauder.holderHalf_of_lipschitzOn (U := Q) (G := h.grad) (L := (L : ℝ))
    (D := D) L.2
    (fun p hp q hq => by simpa only [dist_eq_norm] using hlip.dist_le_mul p hp q hq)
    (fun p hp q hq => by simpa only [dist_eq_norm] using hD hp hq)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hg1.continuous.continuousOn
  let r := Real.rpow 3 ((m : ℝ) / 2)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  let Kh := max ((L : ℝ) * Real.sqrt D) (max 0 B / r)
  have hKh : 0 ≤ Kh := (mul_nonneg L.2 (Real.sqrt_nonneg _)).trans (le_max_left _ _)
  refine ⟨Kh, hKh, ?_, ?_, ?_⟩
  · intro p hp q hq
    exact (hhold p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx
    have hex : r * (max 0 B / r) = max 0 B := by rw [mul_div_cancel₀ _ hr.ne']
    exact (hB x (subset_closure hx)).trans
      ((le_max_right 0 B).trans (hex ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le))
  · intro x _
    have he : slopeCLM (h.grad x) = fderiv ℝ f x := by
      ext v
      rw [slopeCLM_apply, vecDot]
      simp only [hform]
      have hv : (∑ i : Fin d, v i • basisVec i) = v := by
        ext j
        simp [basisVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      calc
        _ = ∑ i : Fin d, fderiv ℝ f x (v i • basisVec i) := by
          simp only [map_smul, smul_eq_mul, mul_comm]
        _ = _ := by rw [← map_sum, hv]
    rw [he]
    exact (hdiff x).hasFDerivAt.hasFDerivWithinAt

/-- Replace a smooth datum's weak gradient by its classical representative.
The solution's value field stays fixed and its gradient stays fixed almost
everywhere. This also preserves the genuinely zero datum. -/
theorem cutoff_smooth_dirichlet_representatives {m : ℤ} {a : CoeffField d}
    {u h : H1Function (openCubeSet (originCube d m))} {g : Vec d → Vec d}
    (hs : ContDiff ℝ (⊤ : ℕ∞) h.toFun)
    (hu : IsDirichletSolutionOn a (originCube d m) u h g) :
    let Q := openCubeSet (originCube d m)
    ∃ (v b : H1Function Q) (Kh : ℝ),
      v.toFun = u.toFun ∧ v.grad =ᵐ[volume.restrict Q] u.grad ∧
      (h.toFun = 0 → b = 0 ∧ Kh = 0) ∧ 0 ≤ Kh ∧
      IsDirichletSolutionOn a (originCube d m) v b g ∧
      HolderSeminormBoundOn Q (1 / 2) Kh b.grad ∧
      (∀ x ∈ Q, ‖b.grad x‖ ≤ Real.rpow 3 ((m : ℝ) / 2) * Kh) ∧
      HasGradientOn Q b.toFun b.grad := by
  classical
  intro Q
  obtain ⟨w, hw, hwg⟩ := hu.1
  let make (b : H1Function Q) := b + w.toH1Function
  have transfer (b : H1Function Q) (hb : b.toFun = h.toFun) :
      (make b).toFun = u.toFun ∧ (make b).grad =ᵐ[volume.restrict Q] u.grad ∧
      IsDirichletSolutionOn a (originCube d m) (make b) b g := by
    have hvval : (make b).toFun = u.toFun := by
      funext x
      simp only [make, H1Function.add_toFun, hb, hw]
    have hloc (z : H1Function Q) (i : Fin d) :
        LocallyIntegrableOn (fun x => z.grad x i) Q volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict ((z.gradMemL2 i).locallyIntegrable (by norm_num))
    have hae : (make b).grad =ᵐ[volume.restrict Q] u.grad := by
      apply ((ae_all_iff (p := fun x i => (make b).grad x i = u.grad x i)).mpr ?_).mono
      · exact fun x hx => funext (hx : ∀ i, _)
      · intro i
        have hg := (make b).hasWeakGradient i
        rw [hvval] at hg
        exact HasWeakPartialDerivOn.ae_eq (isOpen_openCubeSet _) (hloc _ i) (hloc _ i) hg
          (u.hasWeakGradient i)
    refine ⟨hvval, hae, ⟨⟨w, fun _ => rfl, fun _ => rfl⟩, fun φ => ?_⟩⟩
    rw [integral_congr_ae (hae.mono fun x hx =>
      congrArg (fun z => vecDot (matVecMul (a x) z) (φ.toH1Function.grad x)) hx)]
    exact hu.2 φ
  by_cases hz : h.toFun = 0
  · obtain ⟨hval, hgrad, hsol⟩ := transfer 0 hz.symm
    exact ⟨make 0, 0, 0, hval, hgrad, fun _ => ⟨rfl, rfl⟩, le_rfl, hsol,
      Algsuperdiff.Section4.Provider.Holder.holderSeminormBoundOn_zeroH1_grad _,
      Algsuperdiff.Section4.Provider.Holder.norm_zeroH1_grad_le m,
      Algsuperdiff.Section4.Provider.Holder.hasGradientOn_zeroH1⟩
  · obtain ⟨Kh, hK, hHol, hsup, hgrad⟩ := cutoff_smooth_gradient_data (m := m) hs
    let b := H1Function.ofContDiffOnIsOpenBoundedConvexDomain
      (isOpenBoundedConvexDomain_openCubeSet (originCube d m)) (hs.of_le (by simp))
    obtain ⟨hval, hgr, hsol⟩ := transfer b rfl
    exact ⟨make b, b, Kh, hval, hgr, fun h => (hz h).elim, hK, hsol, hHol, hsup, hgrad⟩

end SpontaneousStochasticity.CutoffRegularity
