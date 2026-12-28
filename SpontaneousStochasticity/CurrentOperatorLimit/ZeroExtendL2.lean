module

public import SpontaneousStochasticity.Statements.Defs.HasSobolevNormLE
public import Algsuperdiff.Section4.Provider.ExcessDecay.OddReflectionGlue
import SpontaneousStochasticity.CurrentOperatorLimit.SobolevLimit

/-! # Zero extension of cube loads in the Fourier carrier -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Filter Homogenization MeasureTheory
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Topology

private theorem memLp_oplimit_zeroExtend {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (f : ScalarL2 Q) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) => Complex.ofReal (zeroExtend Q f (WithLp.ofLp x)))
      2 volume :=
  (((memLp_indicator_iff_restrict hQ).2 (Lp.memLp f)).comp_measurePreserving
    (PiLp.volume_preserving_ofLp _)).ofReal

/-- Zero extension in the complex Euclidean-coordinate L² carrier of
`HasSobolevNormLE`. -/
noncomputable def oplimitZeroExtendL2 {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (f : ScalarL2 Q) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_oplimit_zeroExtend hQ f).toLp _

theorem oplimitZeroExtendL2_ae {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (f : ScalarL2 Q) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      oplimitZeroExtendL2 hQ f x = Complex.ofReal (zeroExtend Q f (WithLp.ofLp x)) :=
  (memLp_oplimit_zeroExtend hQ f).coeFn_toLp

/-- The extension preserves the unnormalized L² norm. -/
theorem norm_oplimitZeroExtendL2 {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (f : ScalarL2 Q) : ‖oplimitZeroExtendL2 hQ f‖ = ‖f‖ := by
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let g : EuclideanSpace ℝ (Fin d) → ℝ := zeroExtend Q f ∘ e
  have hg : MemLp g 2 volume :=
    ((memLp_indicator_iff_restrict hQ).2 (Lp.memLp f)).comp_measurePreserving he
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (oplimitZeroExtendL2_ae hQ f)]
  have heq : eLpNorm (fun x => Complex.ofReal (g x)) 2 volume = eLpNorm g 2 volume :=
    eLpNorm_congr_norm_ae hg.ofReal.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real (g x))
  rw [show (fun x => Complex.ofReal (zeroExtend Q (⇑f) (WithLp.ofLp x))) =
    fun x => Complex.ofReal (g x) from rfl, heq,
    show g = Q.indicator (⇑f) ∘ e from rfl,
    eLpNorm_comp_measurePreserving ((memLp_indicator_iff_restrict hQ).2
      (Lp.memLp f)).aestronglyMeasurable he, eLpNorm_indicator_eq_eLpNorm_restrict hQ]

/-- Zero extension is continuous in the strong L² topology. -/
theorem isometry_oplimitZeroExtendL2 {d : ℕ} {Q : Set (Vec d)} (hQ : MeasurableSet Q) :
    Isometry (oplimitZeroExtendL2 hQ) := by
  refine Isometry.of_dist_eq fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm, ← norm_oplimitZeroExtendL2 hQ (f - g)]
  congr 1
  apply Lp.ext
  have hae : zeroExtend Q (⇑(f - g)) =ᵐ[volume]
      zeroExtend Q (fun x => f x - g x) :=
    (ae_eq_restrict_iff_indicator_ae_eq hQ).1 (Lp.coeFn_sub f g)
  have he : MeasurePreserving (MeasurableEquiv.toLp 2 (Vec d)).symm volume volume :=
    PiLp.volume_preserving_ofLp _
  filter_upwards [Lp.coeFn_sub (oplimitZeroExtendL2 hQ f) (oplimitZeroExtendL2 hQ g),
    oplimitZeroExtendL2_ae hQ f, oplimitZeroExtendL2_ae hQ g, oplimitZeroExtendL2_ae hQ (f - g),
    he.quasiMeasurePreserving.ae_eq_comp hae] with x hsub hf hg hfg hind
  rw [hsub, Pi.sub_apply, hf, hg, hfg, ← Complex.ofReal_sub]
  congr 1
  change zeroExtend Q (⇑(f - g)) (WithLp.ofLp x) =
    zeroExtend Q (fun y => f y - g y) (WithLp.ofLp x) at hind
  rw [hind]
  by_cases hx : WithLp.ofLp x ∈ Q
  · simp only [zeroExtend, Set.indicator_of_mem hx]
  · simp only [zeroExtend, Set.indicator_of_notMem hx, sub_zero]

/-- The norm bound survives a strong L² limit of the original cube loads. -/
theorem hasSobolevNormLE_zeroExtend_of_tendsto {d : ℕ} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (s : ℝ) (u : ℕ → ScalarL2 Q) (U : ScalarL2 Q)
    (hu : Tendsto u atTop (𝓝 U)) (C : ℝ)
    (h : ∀ n, HasSobolevNormLE s (zeroExtend Q (u n)) C) :
    HasSobolevNormLE s (zeroExtend Q U) C := by
  classical
  have hb (n : ℕ) : ∃ v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      TemperedDistribution.besselPotential _ ℂ s (Lp.toTemperedDistribution (oplimitZeroExtendL2 hQ (u n))) =
        Lp.toTemperedDistribution v ∧ ‖v‖ ≤ C := by
    obtain ⟨w, v, hw, hv, hC⟩ := h n
    have he : w = oplimitZeroExtendL2 hQ (u n) :=
      Lp.ext (Filter.EventuallyEq.trans hw
        (Filter.EventuallyEq.symm (oplimitZeroExtendL2_ae hQ (u n))))
    exact ⟨v, he ▸ hv, hC⟩
  choose v hv hC using hb
  obtain ⟨V, hV, hnorm⟩ := exists_besselPotential_limit_norm_le s
    (fun n => oplimitZeroExtendL2 hQ (u n)) v (oplimitZeroExtendL2 hQ U)
    (((isometry_oplimitZeroExtendL2 hQ).continuous.tendsto U).comp hu) hv C hC
  exact ⟨oplimitZeroExtendL2 hQ U, V, oplimitZeroExtendL2_ae hQ U, hV, hnorm⟩

end SpontaneousStochasticity.CurrentOperatorLimit
