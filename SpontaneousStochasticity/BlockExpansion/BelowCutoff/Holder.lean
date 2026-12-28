module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Primitive
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Depth
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.TopEnergy
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Oscillation
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Descent
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Patch
import SpontaneousStochasticity.BlockExpansion.BelowCutoff.Pinned

/-! # The 32nd moment of the scaled Hölder seminorm below the cutoff -/

public section

namespace SpontaneousStochasticity.BlockExpansion.BelowCutoff

open Homogenization MeasureTheory Filter Interfaces.Common
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

variable {d : ℕ} {γ cstar R : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem rescale {m r : ℤ} {β a b D Z T E C O : ℝ} (hR : 0 ≤ R)
    (ht : 0 ≤ T) (hd : 0 ≤ D) (hw : β * ((r : ℝ) - m) ≤ R)
    (hv : (3 : ℝ)^((1-β) * (r : ℝ)) * |a-b| ≤ R * T * O * D)
    (ho : (3 : ℝ)^(-r) * O ≤ C * Z * E) :
    |(3 : ℝ)^(-β * (m : ℝ)) * a - 3^(-β * (m : ℝ)) * b| ≤
      (3 : ℝ)^R * R * C * (T * Z * E) * D := by
  have he : (3 : ℝ)^(-β * (m : ℝ)) =
      (3 : ℝ)^(β * ((r : ℝ) - m)) * (3 : ℝ)^(-r) * (3 : ℝ)^((1-β) * (r : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), Int.cast_neg]
    congr 1
    ring
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ)^(-β * (m : ℝ))), he,
    mul_assoc _ _ |a-b|]
  calc
    _ ≤ (3 : ℝ)^R * (3 : ℝ)^(-r) * (R * T * O * D) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw) (by positivity)) hv
          (by positivity) (by positivity)
    _ = (3 : ℝ)^R * R * T * D * (3^(-r) * O) := by ring
    _ ≤ (3 : ℝ)^R * R * T * D * (C * Z * E) := mul_le_mul_of_nonneg_left ho (by positivity)
    _ = _ := by ring

private theorem rate_holder (hR : 0 < R) :
    64 * (R / 256) * Real.log 3 < R^2 / R := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  rw [sq, mul_div_cancel_right₀ _ hR.ne']
  linarith only [mul_le_mul_of_nonneg_left h hR.le, hR]

private theorem holder_depth [NeZero d] (hreg : isCutoffPairingRegularityConstant d cstar R) :
    ∃ B g : ℝ, 0 < B ∧ 0 < g ∧ g ≤ 1/32 ∧ R * Real.sqrt g ≤ 1/4 ∧
    ∀ {γ : ℝ}, 0 < γ → γ ≤ g →
    ∀ {P : ProbabilityMeasure (ShellSequence d)}, ShellLaw d γ cstar P →
    ∀ (ν : Set.Ioi (0 : ℝ)) (r : ℤ) (z : Vec d),
    ∃ X : ShellSequence d → ℕ,
      Moment P 128 B (fun ω => (3 : ℝ) ^ (R * Real.sqrt γ * (X ω : ℝ) / 2)) ∧
      ∀ᵐ ω ∂P.toMeasure, Interior R (R * Real.sqrt γ) ν r z (X ω) ω := by
  have hR := zero_lt_one.trans_le hreg.choose_spec.choose_spec.choose_spec.2.2.1
  obtain ⟨B, g, hB, hg, hg32, hcap, H⟩ := depth hreg le_rfl (rate_holder hR)
  refine ⟨B, min g ((1/256)^2), hB, by positivity, (min_le_left _ _).trans hg32,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hR.le).trans hcap, ?_⟩
  intro γ hγ hsmall P hP ν r z
  have hs := Real.sqrt_le_sqrt (le_min_iff.mp hsmall).2
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/256)] at hs
  exact H hγ (le_min_iff.mp hsmall).1 hP ν r z _ ((mul_le_mul_of_nonneg_left hs hR.le).trans_eq
    (by ring))

/-- The Hölder estimate and existence assertion of Lemma 4.14. The
normalizing scalar in the load term is immaterial for a zero load. -/
theorem holder_and_existence (hs : stationaryGradientsStmt) (hf : cutoffFieldsStmt)
    (hc : 0 < cstar) (hd : 2 ≤ d) [NeZero d]
    (hreg : isCutoffPairingRegularityConstant d cstar R) :
    ∃ C g : ℝ, 0 < C ∧ 0 < g ∧ g ≤ 1/32 ∧ R * Real.sqrt g ≤ 1/4 ∧
    ∀ {γ : ℝ}, 0 < γ → γ ≤ g →
    ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m r : ℤ), m ≤ r → ((r-m : ℤ) : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      ∀ (adj : Bool) (e : Vec d), Book.Ch02.vecNorm e = 1 →
      (∃ v, Pinned hP ν r adj e v) ∧
      ∀ v, Pinned hP ν r adj e v → ∀ (z : Vec d) (s : ℝ),
        Moment P 32 C (fun ω => Pairing.holderPairNorm m (R * Real.sqrt γ) s
          (cube z (m+5)) (v ω) 0) := by
  have hR := zero_lt_one.trans_le hreg.choose_spec.choose_spec.choose_spec.2.2.1
  obtain ⟨B, g₁, hB, hg₁, hg32, hcap, HB⟩ := holder_depth hreg
  obtain ⟨K, g₂, hK, hg₂, HK⟩ := top_energy hs d cstar hc
  obtain ⟨L, g₃, hL, hg₃, HL⟩ := inverse_moment hf hc hd
  obtain ⟨C, hC, HC⟩ := oscillation d
  let A := (3 : ℝ)^R * R * C
  have hA : 0 < A := by unfold A; positivity
  let J := A * (B * L * K)
  have hJ : 0 < J := by unfold J; positivity
  have hpatch (t : ℝ) (ht : 0 < t) : 0 < patchCost d t := by
    unfold patchCost
    have := Fintype.card_pos (α := Fin d → Fin 9)
    positivity
  refine ⟨patchCost d (patchCost d (patchCost d J)), min g₁ (min g₂ g₃),
    hpatch _ (hpatch _ (hpatch _ hJ)), by positivity, (min_le_left _ _).trans hg32,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hR.le).trans hcap, ?_⟩
  intro γ hγ hsmall P hP ν m r hm hw adj e he
  rw [le_min_iff, le_min_iff] at hsmall
  let β := R * Real.sqrt γ
  have hβ : β ≤ 1/4 := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmall.1) hR.le).trans hcap
  have hβ' : 0 ≤ β := mul_nonneg hR.le (Real.sqrt_nonneg _)
  have HX := HB hγ hsmall.1 hP ν r
  constructor
  · apply exists_pinned (R := R) (b := β) hs hP ν r adj e
    intro z
    obtain ⟨X, _, hi⟩ := HX z
    exact hi.mono fun ω hω => ⟨X ω, hω⟩
  intro v hv z s
  have hv' := primitive_pinned hv
  have hcont := hv'.mono fun _ h => h.1
  let w := fun ω x => (3 : ℝ)^(-β * (m : ℝ)) * v ω x
  have hwc : ∀ᵐ ω ∂P.toMeasure, Continuous (w ω) :=
    hcont.mono fun _ h => continuous_const.mul h
  refine holder_moment_of_control hv.1 hcont (patch_six (C := J)
    (by linarith only [hβ]) (by linarith only [hβ']) hwc ?_ hm z) s
  intro y
  obtain ⟨X, hX, hi⟩ := HX y
  have hZ := HL hγ hsmall.2.2 hP ν r adj y
  have hE := HK hγ hsmall.2.1 hP ν r r le_rfl adj e y he
  have hXZ := moment_mul (by norm_num [Real.holderTriple_iff] :
    (128 : ℝ).HolderTriple 128 64) hB.le hX hZ
  have hprod := moment_mul (by norm_num [Real.holderTriple_iff] :
    (64 : ℝ).HolderTriple 64 32) (mul_nonneg hB.le hL.le) hXZ hE
  refine ⟨_, moment_scale hA.le hprod, ?_⟩
  filter_upwards [hi, hv', harmonic hs hP ν r adj e] with ω hiω hvω ha
  obtain ⟨u, hu, hg⟩ := hvω.2 y r
  have hu' := ha _ _ u hg
  let t := effectiveDiffusivity P hP r ν
  have ho := HC hP ν r t adj y ω u _ hg hu'
  obtain ⟨v', hv'e, hv'c, hbound⟩ := (hiω adj u hu').1
  have heq := Measure.eqOn_open_of_ae_eq
    (hv'e.trans (ae_restrict_of_ae_restrict_of_subset (cube_mono y (show r-1 ≤ r by omega)) hu))
    (cube_domain y _).isOpen hv'c hvω.1.continuousOn
  refine ⟨mul_nonneg hA.le (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (energy_nonneg _ _ _ _)), ?_⟩
  intro x hx q hq
  have hb := hbound x hx q hq
  rw [heq hx, heq hq] at hb
  exact rescale hR.le (by positivity) (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
    (width_bound hR.le hγ hw) hb ho

end SpontaneousStochasticity.BlockExpansion.BelowCutoff
