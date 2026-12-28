module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.TopEnergy
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Depth
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Primitive
import SpontaneousStochasticity.Energy.CubeComparison
import SpontaneousStochasticity.Energy.StationaryMoment
import SpontaneousStochasticity.ABKHomogenization.Size

/-! # Descent of the energy below the cutoff -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem width_bound {A : ℝ} (ha : 0 ≤ A) (hγ : 0 < γ) {m r : ℤ}
    (hw : ((r-m : ℤ) : ℝ) ≤ (Real.sqrt γ)⁻¹) :
    A * Real.sqrt γ * ((r : ℝ) - m) ≤ A := by
  rw [← Int.cast_sub, mul_assoc]
  have h := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg γ)
  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hγ).ne'] at h
  exact mul_le_of_le_one_right ha h

private theorem scale_change {ν s t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (h : t / s ≤ 6)
    (Q : Set (Vec d)) (f : Vec d → Vec d) :
    blockNormalizedEnergy ν s Q f ≤ Real.sqrt 6 * blockNormalizedEnergy ν t Q f := by
  unfold blockNormalizedEnergy
  have he : ν / s = (t / s) * (ν / t) := by
    rw [div_mul_div_comm, mul_comm t, mul_div_mul_right _ _ ht.ne']
  rw [he, Real.sqrt_mul' _ (by positivity : 0 ≤ ν / t), mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h)
    (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))

private theorem descent {A : ℝ} (ha : 0 ≤ A) (hR : 1 ≤ R) (hγ : 0 < γ)
    {m r : ℤ} (hw : ((r-m : ℤ) : ℝ) ≤ (Real.sqrt γ)⁻¹)
    {ν : Set.Ioi (0 : ℝ)} {z : Vec d} {X : ℕ} {ω : ShellSequence d}
    (hi : Interior R (A * Real.sqrt γ) ν r z X ω) {adj : Bool}
    {u : H1Function (cube z r)} (hu : IsDivFormWeakSolutionOn (coeff ν r adj ω) (cube z r) u 0)
    {f : Vec d → Vec d} (he : u.grad =ᵐ[volume.restrict (cube z r)] f)
    (hf : MemLp (HilbertVec.ofVec ∘ f) 2 (volume.restrict (cube z r))) (s : ℝ) :
    blockNormalizedEnergy ν s (cube z (m+5)) f ≤
      R * (3 : ℝ)^A * (3 ^ ((d : ℝ) * X / 2) *
        blockNormalizedEnergy ν s (cube z (max r (m+5))) f) := by
  have hK : 1 ≤ R * (3 : ℝ)^A :=
    one_le_mul_of_one_le_of_one_le hR (Real.one_le_rpow (by norm_num) ha)
  have hX : 1 ≤ (3 : ℝ)^((d : ℝ)*X/2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hD := energy_nonneg ν s (cube z (max r (m+5))) f
  rcases le_total r (m+5) with hr | hr
  · rw [max_eq_right hr] at hD ⊢
    exact (le_mul_of_one_le_left hD hX).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hX) hD) hK)
  rw [max_eq_left hr] at hD ⊢
  by_cases hn : m+5 ≤ r - X
  · have hb := (hi adj u hu).2 (m+5) hn s
    rw [energy_congr _ _ (ae_restrict_of_ae_restrict_of_subset (cube_mono z hr) he),
      energy_congr _ _ he] at hb
    have hexp : A * Real.sqrt γ * ((r : ℝ) - ((m+5 : ℤ) : ℝ)) ≤ A :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (by push_cast; linarith :
        (m : ℝ) ≤ ((m+5 : ℤ) : ℝ)) _) (by positivity)).trans (width_bound ha hγ hw)
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (zero_le_one.trans hR))
        (le_mul_of_one_le_left hD hX) hD (zero_le_one.trans hK))
  · have hint := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    have hc := Energy.block_energy_le_of_scale_le z ν s f
      (show ((m+5 : ℤ) : ℝ) ≤ (r : ℝ) by exact_mod_cast hr)
      (by rw [Real.rpow_intCast]; exact hint)
    simp only [Real.rpow_intCast] at hc
    have hd : (r : ℝ) - ((m+5 : ℤ) : ℝ) ≤ X := by
      rw [← Int.cast_sub]
      exact_mod_cast (show r - (m+5) ≤ (X : ℤ) by omega)
    have hx : ((r : ℝ) - ((m+5 : ℤ) : ℝ)) * d / 2 ≤ d * (X : ℝ) / 2 := by
      rw [mul_comm _ (d : ℝ)]
      gcongr
    exact hc.trans ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx) hD).trans
        (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hX) hD) hK))

private theorem rate (hd : 2 ≤ d) (hR : 1 ≤ R) :
    64 * (d : ℝ) * Real.log 3 < (10 * d * R)^2 / R := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := zero_lt_one.trans_le hR
  have hpos : 0 < (d : ℝ) := by linarith
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have he : (10 * (d : ℝ) * R)^2 / R = d * (100 * d * R) := by field_simp; ring
  rw [he, mul_comm 64, mul_assoc]
  apply mul_lt_mul_of_pos_left _ hpos
  have hh := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 100 * (d : ℝ))
  linarith

private theorem ratio_bound {m r : ℤ} (hγ : 0 < γ) (hsmall : γ ≤ 1 / 32)
    (hw : ((r-m : ℤ) : ℝ) ≤ (Real.sqrt γ)⁻¹) :
    2 * (3 : ℝ) ^ (γ * ((r-m : ℤ) : ℝ)) ≤ 6 := by
  have h := mul_le_mul_of_nonneg_left hw hγ.le
  have he : γ * (Real.sqrt γ)⁻¹ = Real.sqrt γ := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hγ).ne', Real.mul_self_sqrt hγ.le]
  have hx : γ * ((r-m : ℤ) : ℝ) ≤ 1 :=
    (h.trans_eq he).trans (Real.sqrt_le_one.mpr (by linarith))
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hx
  rw [Real.rpow_one] at hh
  linarith

/-- The energy term in Lemma 4.14, including cutoffs below the observation scale. -/
theorem energy_moment (hs : stationaryGradientsStmt) (hc : 0 < cstar) (hd : 2 ≤ d)
    [NeZero d] (hreg : isCutoffPairingRegularityConstant d cstar R) :
    ∃ C g : ℝ, 0 < C ∧ 0 < g ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ g →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m r : ℤ), m ≤ r → ((r-m : ℤ) : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      ∀ (adj : Bool) (e z : Vec d), Book.Ch02.vecNorm e = 1 →
      Moment P 32 C (fun ω => energy ν (effectiveDiffusivity P hP m ν)
        (cube z (m+5)) (gradient hP ν r adj e ω)) := by
  have hR := hreg.choose_spec.choose_spec.choose_spec.2.2.1
  let A := 10 * (d : ℝ) * R
  have hA : R ≤ A := le_mul_of_one_le_left (zero_le_one.trans hR)
    (by have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
  have hRp := zero_lt_one.trans_le hR
  obtain ⟨B, g₁, hB, hg₁, _, _, H⟩ := depth hreg hA (rate hd hR)
  obtain ⟨K, g₂, hK, hg₂, HK⟩ := top_energy hs d cstar hc
  obtain ⟨g₃, hg₃, hg32, HL⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hc
  let L := Real.sqrt 6 * (R * (3 : ℝ)^A)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L * (B*K), min g₁ (min g₂ g₃), by positivity, by positivity, ?_⟩
  intro γ hγ hsmall P hP ν m r hmr hw adj e z he
  rw [le_min_iff, le_min_iff] at hsmall
  obtain ⟨X, hX, hi⟩ := H hγ hsmall.1 hP ν r z d le_rfl
  let s := effectiveDiffusivity P hP m ν
  let t := effectiveDiffusivity P hP r ν
  let f := gradient hP ν r adj e
  have hst : t.1 / s.1 ≤ 6 := ((HL γ hγ hsmall.2.2 P hP r ν).2.1 m hmr).2.trans
    (ratio_bound hγ (hsmall.2.2.trans hg32) hw)
  have hY : Moment P 64 B (fun ω => (3 : ℝ) ^ ((d : ℝ) * X ω / 2)) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : ENNReal.ofReal 64 ≤ ENNReal.ofReal 128)).trans hX
  have hD := HK hγ hsmall.2.1 hP ν r _ (le_max_left r (m+5)) adj e z he
  have hbound := moment_scale hL.le (moment_mul
    (by norm_num [Real.holderTriple_iff] : (64 : ℝ).HolderTriple 64 32) hB.le hY hD)
  let D := fun ω => blockNormalizedEnergy ν s (cube z (m+5)) (f ω)
  have hE : (fun ω => energy ν s (cube z (m+5)) (f ω)) =ᵐ[P.toMeasure] ENNReal.ofReal ∘ D := by
    filter_upwards [gradient_mem hP ν r adj e z (m+5)] with ω hω
    exact energy_eq _ _ hω
  unfold Moment
  rw [eLpNorm_congr_ae hE, eLpNorm_ofReal D (Eventually.of_forall fun _ => energy_nonneg _ _ _ _)]
  have hm : AEStronglyMeasurable D P.toMeasure := Energy.block_normalized_energy_aestronglyMeasurable
    hP ν s _ (cube_finite z (m+5)) e (correction hP ν r adj e)
  refine (eLpNorm_mono_ae_real hm ?_).trans hbound
  filter_upwards [hi, gradient_mem hP ν r adj e z r,
    Blocksetup.blocksetup_ae_harmonic_potential hP (signed_stationary hP r adj) ν e _
      ((hs d γ cstar P hP r ν adj).2 e).1] with ω hiω hf hp
  obtain ⟨u, hu⟩ := (hp z r).1
  have hdesc := descent (hRp.trans_le hA).le hR hγ hw hiω ((hp z r).2 u hu) hu hf t
  rw [Real.norm_of_nonneg (show 0 ≤ D ω from energy_nonneg _ _ _ _)]
  exact (scale_change ν.2.le t.2 hst _ (f ω)).trans
    ((mul_le_mul_of_nonneg_left hdesc (Real.sqrt_nonneg 6)).trans_eq (mul_assoc _ _ _).symm)

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
