module

public import SpontaneousStochasticity.Sharp.Interfaces
import SpontaneousStochasticity.Sharp.Green.Mean
import SpontaneousStochasticity.Viscous.Stopped.ZeroBoundary

/-! The zero-discount potential as a bounded linear operator. -/

open Homogenization MeasureTheory MarkovProcess Set
open scoped BoundedContinuousFunction ENNReal

namespace SpontaneousStochasticity.Sharp.Green

open Viscous
noncomputable section
public section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}

/-- Occupation evaluated at the starting point. -/
@[expose] def occ (Q : Set (Vec d)) (L : Vec d → PathLaw d) (f : Vec d → ℝ) (x : Vec d) :=
  ∫ w, occupationIntegral Q 0 f w ∂(L x).toMeasure

theorem occ_congr {f g : Vec d → ℝ} (he : EqOn f g Q) (x : Vec d) :
    occ Q L f x = occ Q L g x := by
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  unfold occupationIntegral
  apply setIntegral_congr_fun (measurableSet_Ici.inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
  intro t ht
  dsimp only
  rw [he (ContinuousPath.mem_of_lt_exitTime Q w t.toNNReal ht.2)]

theorem occ_mul (Q : Set (Vec d)) (L : Vec d → PathLaw d) (c : ℝ)
    (f : Vec d → ℝ) (x : Vec d) :
    occ Q L (fun y => c * f y) x = c * occ Q L f x := by
  simp only [occ, occupationIntegral, neg_zero, zero_mul, Real.exp_zero, one_mul, integral_const_mul]

private theorem occ_le {x : Vec d} (hQ : IsOpen Q)
    (hm : (∫⁻ w, ContinuousPath.exitTime Q w ∂(L x).toMeasure) < ⊤)
    (f : Vec d →ᵇ ℝ) :
    ‖occ Q L f x‖ ≤ ‖f‖ * ∫ w, (ContinuousPath.exitTime Q w).toReal ∂(L x).toMeasure := by
  rw [← integral_const_mul]
  have ht := ContinuousPath.measurable_exitTime Q hQ
  apply norm_integral_le_of_norm_le
    ((integrable_toReal_of_lintegral_ne_top ht.aemeasurable hm.ne).const_mul _)
  filter_upwards [ae_lt_top ht hm.ne] with w hw
  have he : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ContinuousPath.exitTime Q w} =
      Ico 0 (ContinuousPath.exitTime Q w).toReal := by
    ext t
    exact and_congr_right (fun hs => ENNReal.ofReal_lt_iff_lt_toReal hs hw.ne)
  simp only [occupationIntegral, he, neg_zero, zero_mul, Real.exp_zero, one_mul]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top
    (C := ‖f‖) (fun t _ => f.norm_coe_le_norm _)).trans ?_
  simp [Measure.real, Real.volume_Ico]

variable {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
    {z : Vec d} {l : ℝ}

private theorem occ_sub (hL : IsViscousPathFamily hg j ν L)
    (hl : 0 < l) {x : Vec d} (hx : x ∈ openCube z l) (f g : Vec d →ᵇ ℝ) :
    occ (openCube z l) L (f - g : Vec d →ᵇ ℝ) x =
      occ (openCube z l) L f x - occ (openCube z l) L g x := by
  have hm := viscous_mean_exit_finite hL z hl hx
  have hQ := (viscousCube_domain z l).1
  have hi (u : Vec d →ᵇ ℝ) := integrable_occupationIntegral hQ (lam := 0) le_rfl
    u.continuous.measurable u.norm_coe_le_norm hm
  unfold occ
  rw [← integral_sub (hi f) (hi g)]
  exact integral_congr_ae (ae_occupationIntegral_sub le_rfl f.continuous.measurable
    g.continuous.measurable f.norm_coe_le_norm g.norm_coe_le_norm hQ hm)

variable [NeZero d]

private theorem ambient_occ (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L)
    (z : Vec d) (hl : 0 < l) (f : Vec d →ᵇ ℝ) :
    Continuous ((openCube z l).indicator (occ (openCube z l) L f)) := by
  classical
  let Q := openCube z l
  let g : Q →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (f.continuous.comp continuous_subtype_val) ‖f‖ fun x => f.norm_coe_le_norm x
  let v := viscousCubeRep hg j ν hd z hl 0 le_rfl (extendCubeDatum Q g)
    (measurable_extendCubeDatum z l g) (abs_extendCubeDatum_le_norm z l g)
  have he : EqOn (extendCubeDatum Q g) f Q := by
    intro x hx
    rw [extendCubeDatum_apply, dite_eq_left hx]
    rfl
  suffices Q.indicator (occ Q L f) = ⇑v by rw [this]; exact v.continuous
  funext x
  by_cases hx : x ∈ Q
  · rw [indicator_of_mem hx, ← occ_congr he]
    exact (viscousCubeRep_eq_integral_of_isViscousPathFamily hd hL z hl 0 le_rfl g hx).symm
  · rw [indicator_of_notMem hx]
    exact ((viscousCubeRep_spec hg j ν hd z hl 0 le_rfl _
      (measurable_extendCubeDatum z l g) (abs_extendCubeDatum_le_norm z l g)).1 x hx).symm

/-- Zero extension turns expected occupation into a continuous linear map
on bounded continuous functions with the uniform norm. -/
theorem exists_operator (hd : 2 ≤ d) (hL : IsViscousPathFamily hg j ν L)
    (z : Vec d) (hl : 0 < l) :
    ∃ B : (Vec d →ᵇ ℝ) →L[ℝ] (Vec d →ᵇ ℝ), ∀ f x,
      B f x = (openCube z l).indicator (occ (openCube z l) L f) x := by
  classical
  let Q := openCube z l
  obtain ⟨C, hC, hbound⟩ := mean_control hd hL z hl
  have hb (f : Vec d →ᵇ ℝ) (x) : ‖Q.indicator (occ Q L f) x‖ ≤ C * ‖f‖ := by
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx, mul_comm]
      exact (occ_le (viscousCube_domain z l).1 (viscous_mean_exit_finite hL z hl hx) f).trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbound x hx)) (norm_nonneg _))
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
  let T (f : Vec d →ᵇ ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup _
    (ambient_occ hd hL z hl f) _ (hb f)
  have hs (f g : Vec d →ᵇ ℝ) : T (f - g) = T f - T g := by
    ext x
    change Q.indicator _ x = Q.indicator (occ Q L f) x - Q.indicator (occ Q L g) x
    by_cases hx : x ∈ Q
    · simp only [indicator_of_mem hx]
      exact occ_sub hL hl hx f g
    · simp [hx]
  let A : (Vec d →ᵇ ℝ) →ₗ[ℝ] (Vec d →ᵇ ℝ) := {
    toFun := T
    map_add' := by
      intro f g
      have hh := hs (f + g) g
      rw [add_sub_cancel_right] at hh
      exact (eq_sub_iff_add_eq.mp hh).symm
    map_smul' := by
      intro c f
      ext x
      change Q.indicator (occ Q L (fun y => c * f y)) x = c * Q.indicator (occ Q L f) x
      by_cases hx : x ∈ Q
      · simp only [indicator_of_mem hx, occ_mul]
      · simp [hx] }
  exact ⟨A.mkContinuous C fun f => (BoundedContinuousFunction.norm_le
    (mul_nonneg hC (norm_nonneg f))).mpr (hb f), fun _ _ => rfl⟩

end
end
end SpontaneousStochasticity.Sharp.Green
