module

public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Test
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Annealed estimates for weighted local products -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

open Pairing

abbrev Field (d : ℕ) := ShellSequence d → Vec d → Vec d

noncomputable def product (m : ℤ) (ν : Set.Ioi (0 : ℝ)) (ψ : Vec d → ℝ)
    (g k : Field d) (ω : ShellSequence d) := bracket m ν.1 ψ (g ω) (k ω)

/-- A bound by an integrable majorant. This also applies before measurability
of a difference of spatial averages has been established. -/
def Major (P : ProbabilityMeasure (ShellSequence d)) (f : ShellSequence d → ℝ) (C : ℝ) : Prop :=
  ∃ E, Integrable E P.toMeasure ∧ (∫ ω, E ω ∂P.toMeasure) ≤ C ∧
    ∀ᵐ ω ∂P.toMeasure, |f ω| ≤ E ω

lemma Major.mean {f : ShellSequence d → ℝ} {C : ℝ} (h : Major P f C) :
    |∫ ω, f ω ∂P.toMeasure| ≤ C := by
  obtain ⟨E,hi,hb,he⟩ := h
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi (by simpa only [Real.norm_eq_abs] using he)).trans hb

lemma Major.three {f g h k : ShellSequence d → ℝ} {A B C : ℝ}
    (hf : Major P f A) (hg : Major P g B) (hh : Major P h C)
    (he : ∀ᵐ ω ∂P.toMeasure, k ω = f ω + g ω - h ω) : Major P k (A+B+C) := by
  obtain ⟨E,i,j,l⟩ := hf
  obtain ⟨F,i',j',l'⟩ := hg
  obtain ⟨G,i'',j'',l''⟩ := hh
  refine ⟨fun ω => E ω + F ω + G ω, (i.add i').add i'', ?_, ?_⟩
  · dsimp only
    rw [integral_add (f := fun ω => E ω + F ω) (i.add i') i'', integral_add i i']
    exact add_le_add (add_le_add j j') j''
  · filter_upwards [he,l,l',l''] with ω he hf hg hh
    rw [he]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hf hg)) hh)

variable {m : ℤ} {β B s R A C : ℝ} {ν : Set.Ioi (0 : ℝ)} {ψ : Vec d → ℝ}

/-- The gradient has local solution witnesses with a common fourth moment bound. -/
def Sized (P : ProbabilityMeasure (ShellSequence d)) (ν : Set.Ioi (0 : ℝ))
    (m : ℤ) (β s : ℝ) (a : Bool) (g : Field d) (C : ℝ) : Prop :=
  ∃ Y : ShellSequence d → ℝ≥0∞, eLpNorm Y 4 P.toMeasure ≤ ENNReal.ofReal C ∧
    ∀ᵐ ω ∂P.toMeasure, Local m β ν.1 s (coeff ν m a ω) (g ω) (Y ω)

lemma finite_four {Y : ShellSequence d → ℝ≥0∞} (hy : eLpNorm Y 4 P.toMeasure ≤ ENNReal.ofReal C) :
    ∀ᵐ ω ∂P.toMeasure, Y ω < ∞ := by
  have hm : MemLp Y 4 P.toMeasure := hy.trans_lt ENNReal.ofReal_lt_top
  have hi := hm.integrable (by norm_num)
  apply ae_lt_top' hi.aestronglyMeasurable.aemeasurable
  simpa using hi.hasFiniteIntegral.ne

private lemma real_four {Y : ShellSequence d → ℝ≥0∞}
    (hy : eLpNorm Y 4 P.toMeasure ≤ ENNReal.ofReal C) :
    eLpNorm (fun ω => (Y ω).toReal) 4 P.toMeasure ≤ ENNReal.ofReal C := by
  have hm : MemLp Y 4 P.toMeasure := hy.trans_lt ENNReal.ofReal_lt_top
  refine (eLpNorm_mono_enorm_ae
    hm.aestronglyMeasurable.aemeasurable.ennreal_toReal.aestronglyMeasurable ?_).trans hy
  filter_upwards with ω
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

private lemma integrate {Y Z X : ShellSequence d → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hy : eLpNorm Y 4 P.toMeasure ≤ ENNReal.ofReal A)
    (hz : eLpNorm Z 4 P.toMeasure ≤ ENNReal.ofReal B)
    (hx : eLpNorm X 4 P.toMeasure ≤ ENNReal.ofReal C)
    {f : ShellSequence d → ℝ}
    (hb : ∀ᵐ ω ∂P.toMeasure, |f ω| ≤ K * Y ω * Z ω * X ω) :
    Major P f (K * A * B * C) := by
  let : ENNReal.HolderTriple 4 4 2 := by
    have h : (4 : ℝ).HolderTriple 4 2 := by norm_num [Real.holderTriple_iff]
    simpa only [ENNReal.ofReal_ofNat] using h.ennrealOfReal
  let E := K • ((Y • Z) • X)
  have he : eLpNorm E 1 P.toMeasure ≤ ENNReal.ofReal (K*A*B*C) := by
    rw [show K*A*B*C = K*(A*B*C) by ring, ENNReal.ofReal_mul hK,
      ENNReal.ofReal_mul (mul_nonneg hA hB), ENNReal.ofReal_mul hA]
    have h₁ : eLpNorm (Y • Z) 2 P.toMeasure ≤ ENNReal.ofReal A * ENNReal.ofReal B :=
      (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 4) (q := 4) (by norm_num)).trans
        (mul_le_mul' hy hz)
    have h₂ : eLpNorm X 2 P.toMeasure ≤ ENNReal.ofReal C :=
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans hx
    have h₃ : eLpNorm ((Y • Z) • X) 1 P.toMeasure ≤
        ENNReal.ofReal A * ENNReal.ofReal B * ENNReal.ofReal C :=
      (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one).trans (mul_le_mul' h₁ h₂)
    refine (eLpNorm_const_smul_le' (c := K) (f := (Y • Z) • X)).trans (mul_le_mul' ?_ h₃)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hK]
  have hi : Integrable E P.toMeasure := memLp_one_iff_integrable.mp
    (he.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨E, hi, ?_, ?_⟩
  · rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable] at he
    have hb' := (enorm_integral_le_lintegral_enorm E).trans he
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hb'
    exact (le_abs_self _).trans hb'
  · simpa only [E, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_assoc] using hb

noncomputable def factor (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ)
    (R : ℝ) (a : Bool) := if a then (localPairingFourthMoment hP R m ν).toReal else 1

structure Score (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ)
    (R : ℝ) (ψ : Vec d → ℝ) : Prop where
  finite : localPairingFourthMoment hP R m ν < ∞
  norm : eLpNorm (localPairingRandomScore hP R m ν 0) 4 P.toMeasure =
    localPairingFourthMoment hP R m ν
  bound : ∀ᵐ ω ∂P.toMeasure, Signed m (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν)
    ν ω (localPairingRandomScore hP R m ν 0 ω) ψ

lemma score_norm (hP : ShellLaw d γ c P) (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (R : ℝ)
    (hm : Measurable (localPairingRandomScore hP R m ν 0)) :
    eLpNorm (localPairingRandomScore hP R m ν 0) 4 P.toMeasure =
      localPairingFourthMoment hP R m ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have he (x : ℝ≥0∞) : ‖x‖ₑ ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    simp
  simp only [he, localPairingFourthMoment]

lemma Sized.mem {a : Bool} {g : Field d} (h : Sized P ν m β s a g A) :
    ∀ᵐ ω ∂P.toMeasure, MemVectorL2 (box d m) (g ω) := by
  obtain ⟨_,_,hh⟩ := h
  exact hh.mono fun _ h => h.mem

/-- Hölder's inequality bounds either signed pairing using the same two
fourth moment bounds. Only the adjoint case uses the fourth moment of the score. -/
lemma estimate (hψ : Test m B ψ) (hp : Score hP ν m R ψ) {a : Bool} {g k : Field d}
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hu : Sized P ν m (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν) false g A)
    (hv : Sized P ν m (R * Real.sqrt γ) (effectiveDiffusivity P hP m ν) a k C) :
    Major P (product m ν ψ g k)
      (cost d B * (effectiveDiffusivity P hP m ν : ℝ) * A * C * factor hP ν m R a) := by
  obtain ⟨Y,hy,hu⟩ := hu
  obtain ⟨Z,hz,hv⟩ := hv
  let X := localPairingRandomScore hP R m ν 0
  have hx : eLpNorm X 4 P.toMeasure ≤ ENNReal.ofReal (localPairingFourthMoment hP R m ν).toReal :=
    (hp.norm.trans (ENNReal.ofReal_toReal hp.finite.ne).symm).le
  have ht := hψ.pos
  have hs := (effectiveDiffusivity P hP m ν).2
  refine integrate (X := fun ω => if a then (X ω).toReal else 1)
    (by unfold cost; positivity) hA hC (by unfold factor; split <;> positivity)
    (real_four hy) (real_four hz) ?_ ?_
  · cases a
    · simp only [Bool.false_eq_true, ite_false, factor]
      rw [eLpNorm_const _ (by norm_num) (by exact NeZero.ne _)]
      simp
    · exact real_four hx
  · filter_upwards [finite_four hx,finite_four hy,finite_four hz,hp.bound,hu,hv]
      with ω x y z h u v
    exact bracket_bound hψ hs x y z a h u v

end SpontaneousStochasticity.BlockExpansion.PairingExpansion
