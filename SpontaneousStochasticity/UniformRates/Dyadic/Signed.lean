module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.UniformRates.FixedData
import SpontaneousStochasticity.Twoform.Adjoint

/-! # The common bound for both signs of a difference of resolvents -/

public section

namespace SpontaneousStochasticity.UniformRates.Dyadic

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set Pairing
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} [NeZero d] {γ : ℝ}

private noncomputable def output (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (f : UnitLoad (openCube (0 : Vec d) 3)) :
    ScalarL2 (openCube (0 : Vec d) 3) :=
  toL2 (killedResolvent hg j 0 3 ν.2 zero_le_one f.1.1)

private theorem forward_bound (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) {μ ν a : Ioi (0 : ℝ)} (hμ : μ ≤ a) (hν : ν ≤ a)
    (f : UnitLoad (openCube (0 : Vec d) 3)) :
    eLpNorm (output hg j μ f - output hg j ν f : ScalarL2 _)
      1 (volume.restrict (openCube (0 : Vec d) 3)) ≤
      resolventSup hg 1 ⟨1, zero_lt_one⟩ a j.1 := by
  let T (r : ℝ) :=
    let Q := openCube (0 : Vec d) r
    let R (t : Ioi (0 : ℝ)) (u : UnitLoad Q) :=
      toL2 (killedResolventOnSamples hg j.1 0 r t.2 zero_le_one u.1.1)
    ⨆ (s : Ioi (0 : ℝ)) (t : Ioi (0 : ℝ)), ⨆ _ : s ≤ a, ⨆ _ : t ≤ a, ⨆ u : UnitLoad Q,
      eLpNorm (R s u - R t u : ScalarL2 Q) 1 (volume.restrict Q)
  change _ ≤ T ((3 : ℝ) ^ ((1 : ℕ+) : ℕ))
  rw [show (3 : ℝ) ^ ((1 : ℕ+) : ℕ) = 3 from pow_one _]
  unfold T
  refine le_iSup_of_le μ (le_iSup_of_le ν (le_iSup_of_le hμ (le_iSup_of_le hν
    (le_iSup_of_le f ?_))))
  simp only [killedResolventOnSamples, dite_eq_left j.2, output, le_refl]

private theorem signed_bound (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (b : Bool) {μ ν a : Ioi (0 : ℝ)} (hμ : μ ≤ a) (hν : ν ≤ a)
    (f : UnitLoad (openCube (0 : Vec d) 3)) :
    let w := if b then killedNegateSample j else j
    eLpNorm (output hg w μ f - output hg w ν f : ScalarL2 _)
      1 (volume.restrict (openCube (0 : Vec d) 3)) ≤
      resolventSup hg 1 ⟨1, zero_lt_one⟩ a j.1 := by
  cases b
  · exact forward_bound hg j hμ hν f
  let Q := openCube (0 : Vec d) 3
  let : IsFiniteMeasure (volume.restrict Q) :=
    (killed_openCube_domain (0 : Vec d) 3).isFiniteMeasure_restrict_volume
  have hadj (t : Ioi (0 : ℝ)) (g : UnitLoad Q) :
      inner ℝ g.1.1 (output hg (killedNegateSample j) t f) =
        inner ℝ f.1.1 (output hg j t g) := by
    rw [real_inner_comm]
    exact (Twoform.twoform_viscous_adjoint_pairing hg j 0 3 t ⟨1, zero_lt_one⟩ g.1.1 f.1.1).symm
  simp only [↓reduceIte]
  rw [l1_eq_sup_inner]
  refine iSup_le fun g => le_trans ?_ (forward_bound hg j hμ hν g)
  rw [inner_sub_right, hadj, hadj, ← inner_sub_right, l1_eq_sup_inner]
  exact le_iSup_of_le f le_rfl

private theorem unit_ae (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (b : Bool) (ν : Ioi (0 : ℝ))
    (f : UnitLoad (openCube (0 : Vec d) 3)) :
    pairingClosedMapExtension (unitRep hd hg j.1 b ν f)
      =ᵐ[volume.restrict (openCube (0 : Vec d) 3)]
        output hg (if b then killedNegateSample j else j) ν f := by
  let w := if b then killedNegateSample j else j
  simp only [unitRep, killedExtendRegular, dite_eq_left j.2]
  have hv := ((killedResolventRep_spec hd hg w 0 zero_lt_three ν.2 zero_le_one
    f.1.1 f.1.2 _).2 rfl).2
  filter_upwards [hv, ae_restrict_mem (killed_openCube_domain (0 : Vec d) 3).isOpen.measurableSet]
    with y hy hyQ
  rw [pairingClosedMapExtension, dite_eq_left (subset_closure hyQ)]
  exact (hy (subset_closure hyQ)).symm

omit [NeZero d] in
private theorem integral_bound {Q W : Set (Vec d)} [IsFiniteMeasure (volume.restrict Q)]
    (hW : W ⊆ Q) {u v : Vec d → ℝ} {U V : ScalarL2 Q}
    (hu : u =ᵐ[volume.restrict Q] U) (hv : v =ᵐ[volume.restrict Q] V) :
    ENNReal.ofReal |(∫ y in W, u y) - ∫ y in W, v y| ≤
      eLpNorm (U - V : ScalarL2 Q) 1 (volume.restrict Q) := by
  have hm := Measure.restrict_mono_set volume hW
  have hU := ((Lp.memLp U).integrable (by norm_num)).mono_measure hm
  have hV := ((Lp.memLp V).integrable (by norm_num)).mono_measure hm
  rw [integral_congr_ae (hu.filter_mono (ae_mono hm)),
    integral_congr_ae (hv.filter_mono (ae_mono hm)), ← integral_sub hU hV,
    ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_enorm_le_eLpNorm_one.trans ?_)
  refine (eLpNorm_mono_measure _ hm).trans_eq ?_
  exact eLpNorm_congr_ae (Lp.coeFn_sub U V).symm

/-- On every regular sample a clipped mean of a signed difference is
bounded by the forward operator supremum divided by the volume lower bound. -/
theorem signed_mean_bound (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (b : Bool) {μ ν a : Ioi (0 : ℝ)} (hμ : μ ≤ a) (hν : ν ≤ a)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (f : UnitLoad (openCube (0 : Vec d) 3))
    (x : closure (openCube (0 : Vec d) 3)) :
    let W := Classical.truncatedOpenCube 0 x.1 3 (2 * r)
    let m (t : Ioi (0 : ℝ)) := (volume W).toReal⁻¹ *
      ∫ y in W, pairingClosedMapExtension (unitRep hd hg j.1 b t f) y
    ENNReal.ofReal |m μ - m ν| ≤
      ENNReal.ofReal ((r ^ d)⁻¹) * resolventSup hg 1 ⟨1, zero_lt_one⟩ a j.1 := by
  intro W m
  let Q := openCube (0 : Vec d) 3
  let : IsFiniteMeasure (volume.restrict Q) :=
    (killed_openCube_domain (0 : Vec d) 3).isFiniteMeasure_restrict_volume
  have hW : W ⊆ Q := inter_subset_right
  have hb := Classical.truncatedOpenCube_volume_bounds (show 0 < 2 * r by positivity)
    (by linarith : 2 * r ≤ 3) x.2
  have hlo : r ^ d ≤ (volume W).toReal := by
    have h := ENNReal.toReal_mono (hb.2.trans_lt ENNReal.ofReal_lt_top).ne hb.1
    rwa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.toReal_ofReal (by positivity)] at h
  unfold m
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (volume W).toReal⁻¹),
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) hlo))
    ((integral_bound hW (unit_ae hd hg j b μ f) (unit_ae hd hg j b ν f)).trans
      (signed_bound hg j b hμ hν f))

end SpontaneousStochasticity.UniformRates.Dyadic
