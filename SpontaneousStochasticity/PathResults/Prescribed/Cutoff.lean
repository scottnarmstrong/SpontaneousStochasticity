module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.Localexit.Bump
import SpontaneousStochasticity.PathResults.Prescribed.Barrier

/-! # A single smooth test translated to each target ball -/

public section

namespace SpontaneousStochasticity.PathResults.Prescribed

open Homogenization Set Localexit

variable {d : ℕ}

private theorem lap_translate (f : Vec d → ℝ) (z : Vec d) :
    euclideanCoordLaplacian (fun y => f (z + y)) = fun y => euclideanCoordLaplacian f (z + y) := by
  have h (g : Vec d → ℝ) (i : Fin d) :
      euclideanCoordDeriv i (fun y => g (z + y)) = fun y => euclideanCoordDeriv i g (z + y) := by
    funext y
    simp only [euclideanCoordDeriv, fderiv_comp_add_left]
  funext y
  simp only [euclideanCoordLaplacian, euclideanCoordSecondDeriv, h, fderiv_comp_add_left]

private theorem lap_real (g : Vec d → ℝ) :
    lap (fun x => (g x : ℂ)) = fun x => (euclideanCoordLaplacian g x : ℂ) := by
  have hz (i : Fin d) : euclideanCoordDeriv i (fun _ => 0) = fun _ => 0 := by
    funext w
    simp [euclideanCoordDeriv]
  have hzero (x : Vec d) : euclideanCoordLaplacian (fun _ => 0) x = 0 := by
    simp [euclideanCoordLaplacian, euclideanCoordSecondDeriv, hz]
  funext x
  simp [lap, hzero]

private theorem bump_support (z : Vec d) : tsupport (goodCubeBump z) ⊆ goodCubeBall z := by
  refine closure_minimal ?_ (isClosed_goodCubeBall z)
  intro x hx
  exact by_contra fun hn => hx (goodCubeBump_eq_zero z x hn)

private theorem target_compact {E : Type} [Zero E] {z : Vec d} {f : Vec d → E}
    (hs : tsupport f ⊆ goodCubeBall z) : HasCompactSupport f := by
  apply (isCompact_closedBall z 1).of_isClosed_subset isClosed_closure
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h : ‖x - z‖ ≤ euclideanDist x z :=
    (HilbertVec.norm_le_norm_ofVec _).trans_eq (euclideanNorm_eq_norm_ofVec _).symm
  exact h.trans ((show euclideanDist x z ≤ 1/32 from hs hx).trans (by norm_num))

/-- The first two Laplacians have bounds depending only on the dimension.
The test vanishes outside the closed target and equals one on the half-size ball. -/
theorem cutoff (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y z : Vec d, euclideanDist y z ≤ 1/8 →
      ∃ f, smoothTest (openCube y 1) f ∧ (∀ x, 0 ≤ (f x).re) ∧
        (∀ x, euclideanDist x z ≤ 1/64 → (f x).re = 1) ∧
        (∀ x, ‖f x‖ ≤ 1) ∧ (∀ x, ¬euclideanDist x z ≤ 1/32 → f x = 0) ∧
        (∀ x, ‖lap f x‖ ≤ M) ∧ (∀ x, ‖lap (lap f) x‖ ≤ M) := by
  let g := goodCubeBump (0 : Vec d)
  have hc := hasCompactSupport_euclideanCoordLaplacian (target_compact (bump_support (0 : Vec d)))
  have hs := contDiff_euclideanCoordLaplacian (goodCubeBump_contDiff (0 : Vec d))
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hs.continuous
  obtain ⟨B, hB⟩ := (hasCompactSupport_euclideanCoordLaplacian hc).exists_bound_of_continuous
    (contDiff_euclideanCoordLaplacian hs).continuous
  refine ⟨max 1 (max A B), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro y z hz
  let f : Wave d := fun x => (g (-z + x) : ℂ)
  have he (x : Vec d) : euclideanDist (-z + x) 0 = euclideanDist x z := by
    unfold euclideanDist
    rw [sub_zero, add_comm, sub_eq_add_neg]
  have hsup : tsupport f ⊆ goodCubeBall z := by
    apply closure_minimal _ (isClosed_goodCubeBall _)
    intro x hx
    by_contra hn
    have hu : -z + x ∉ goodCubeBall 0 := by
      change ¬euclideanDist (-z + x) 0 ≤ _
      rw [he]
      exact hn
    apply hx
    simp only [f, g, goodCubeBump_eq_zero _ _ hu, Complex.ofReal_zero]
  refine ⟨f, ⟨Complex.ofRealCLM.contDiff.comp
    ((goodCubeBump_contDiff 0).comp (contDiff_const.add contDiff_id)), target_compact hsup,
    fun x hx => inside hz ((show euclideanDist x z ≤ 1/32 from hsup hx).trans (by norm_num))⟩,
    fun x => goodCubeBump_nonneg _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact goodCubeBump_eq_one _ _ ((he x).trans_le hx)
  · intro x
    rw [show f x = (g (-z + x) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (goodCubeBump_nonneg _ _)]
    exact goodCubeBump_le_one _ _
  · exact fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsup h))
  · intro x
    simp only [f, lap_real, lap_translate, Complex.norm_real]
    exact (hA _).trans (le_max_of_le_right (le_max_left _ _))
  · intro x
    simp only [f, lap_real, lap_translate, Complex.norm_real]
    exact (hB _).trans (le_max_of_le_right (le_max_right _ _))

end SpontaneousStochasticity.PathResults.Prescribed
