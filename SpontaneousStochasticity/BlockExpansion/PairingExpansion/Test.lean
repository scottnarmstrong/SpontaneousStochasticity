module

public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Window
import SpontaneousStochasticity.Pairing.ObjectiveBound
import SpontaneousStochasticity.Dirmean.Bump
import SpontaneousStochasticity.Dirmean.BumpAverage
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # A common test for the signed pairing and the energy -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

open Pairing PairingScaling

structure Test (m : ℤ) (B : ℝ) (ψ : Vec d → ℝ) : Prop where
  pos : 0 < B
  smooth : ContDiff ℝ 1 ψ
  compact : HasCompactSupport ψ
  support : tsupport ψ ⊆ box d m
  size : pairingTestSize m ψ ≤ ENNReal.ofReal B
  bound : ∀ x, ‖ψ x‖ ≤ B
  mass : (3 : ℝ)^d * volumeAverage (box d m) ψ = 1

lemma tests (d : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ m : ℤ, ∃ ψ : Vec d → ℝ, Test m B ψ := by
  obtain ⟨B, hB, H⟩ := Dirmean.exists_dirichlet_cell_bump d
  refine ⟨B, hB, fun m => ?_⟩
  obtain ⟨ψ, hp⟩ := H m
  have hav := Dirmean.dirichlet_cell_bump_average hp
  obtain ⟨hc, ht, hs, _, _, hb⟩ := hp
  refine ⟨ψ, hB, hc.of_le (by norm_cast), ht, hs.trans ?_, ?_, ?_, ?_⟩
  · rw [Classical.openCube_eq_supBall _ (by positivity), box, cube,
      Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity) (by norm_num)) (by norm_num))
  · unfold pairingTestSize
    simp_rw [euclideanNorm_eq_norm_ofVec]
    exact hb
  · intro x
    rw [Real.norm_eq_abs, ← ENNReal.ofReal_le_ofReal_iff hB.le]
    exact (le_iSup (fun y => ENNReal.ofReal |ψ y|) x).trans ((le_add_right le_rfl).trans hb)
  · rw [box, cube, hav, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity)]

/-- The spatial average with unit mean weight, including viscosity. -/
noncomputable def bracket (m : ℤ) (ν : ℝ) (ψ : Vec d → ℝ) (g k : Vec d → Vec d) : ℝ :=
  ν * ((3 : ℝ)^d * volumeAverage (box d m) (fun x => ψ x * vecDot (g x) (k x)))

noncomputable abbrev cost (d : ℕ) (B : ℝ) := (3 : ℝ)^d * B * ((3 : ℝ)^5)^d

variable {m : ℤ} {B β s : ℝ} {ν : Set.Ioi (0 : ℝ)} {ψ : Vec d → ℝ}

lemma bracket_congr {g g' k k' : Vec d → Vec d}
    (h : g =ᵐ[volume.restrict (box d m)] g') (h' : k =ᵐ[volume.restrict (box d m)] k')
    (v : ℝ) (ψ : Vec d → ℝ) : bracket m v ψ g k = bracket m v ψ g' k' := by
  unfold bracket volumeAverage
  refine congrArg (fun x : ℝ => v * (3 ^ d * ((volume (box d m)).toReal⁻¹ * x))) ?_
  apply integral_congr_ae
  filter_upwards [h,h'] with x hx hy
  rw [hx,hy]

private lemma volume_factor (d : ℕ) (m : ℤ) :
    vol d (m+5) = vol d m * ((3 : ℝ)^5)^d := by
  unfold vol
  rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow, zpow_ofNat]

private lemma forward (hψ : Test m B ψ) (hs : 0 < s)
    (u v : H1Function (box d (m+1))) :
    |bracket m ν.1 ψ u.grad v.grad| ≤ cost d B * s *
      (Real.sqrt (ν.1/s) * Real.sqrt (vol d (m+5))⁻¹ * ‖u.gradToHilbertVectorL2‖) *
      (Real.sqrt (ν.1/s) * Real.sqrt (vol d (m+5))⁻¹ * ‖v.gradToHilbertVectorL2‖) := by
  have hn : 0 < ν.1 := ν.2
  have hv : 0 < vol d m := by unfold vol; positivity
  have hv' : 0 < vol d (m+5) := by unfold vol; positivity
  have h := abs_setIntegral_pairing_grad_le (box_open d m).measurableSet
    (nested (by omega : m ≤ m+1)) u v hψ.smooth.continuous hψ.pos.le
      (fun x _ => by simpa only [Real.norm_eq_abs] using hψ.bound x)
  unfold bracket volumeAverage
  rw [box_vol, ENNReal.toReal_ofReal hv.le, abs_mul, abs_mul, abs_mul, abs_of_pos hn,
    abs_of_pos (by positivity : 0 < (3 : ℝ)^d), abs_of_pos (inv_pos.mpr hv)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv.le)) (by positivity)) hn.le).trans_eq ?_
  have eq (x y : ℝ) : cost d B * s *
      (Real.sqrt (ν.1/s) * Real.sqrt (vol d (m+5))⁻¹ * x) *
      (Real.sqrt (ν.1/s) * Real.sqrt (vol d (m+5))⁻¹ * y) =
      ν.1 * (3 ^ d * ((vol d m)⁻¹ * (B * x * y))) := by
    calc
      _ = cost d B * s * (Real.sqrt (ν.1/s))^2 *
          (Real.sqrt (vol d (m+5))⁻¹)^2 * x * y := by ring
      _ = _ := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), volume_factor]
        unfold cost
        field_simp
  exact (eq _ _).symm

/-- The pointwise conclusion of the local pairing estimate for one fixed test. -/
def Signed (m : ℤ) (β s : ℝ) (ν : Set.Ioi (0 : ℝ)) (ω : ShellSequence d) (X : ℝ≥0∞)
    (ψ : Vec d → ℝ) : Prop :=
  ∀ (u v : H1Function (box d (m+1))) (F G : Vec d → Vec d),
    PairAt (coeff ν m false ω) m β s u F → PairAt (coeff ν m true ω) m β s v G →
    ENNReal.ofReal |ν.1 * volumeAverage (box d m) (fun x => ψ x * vecDot (u.grad x) (v.grad x))| ≤
      pairingTestSize m ψ * ENNReal.ofReal s * holderPairNorm m β s (box d (m+1)) u.toFun F *
        holderPairNorm m β s (box d (m+1)) v.toFun G * X

lemma Local.mem {a : CoeffField d} {g : Vec d → Vec d} {Y : ℝ≥0∞}
    (h : Local m β ν.1 s a g Y) : MemVectorL2 (box d m) g := by
  obtain ⟨u,_,hu,_⟩ := h
  exact (memLp_congr_ae hu).mp (u.grad_memVectorL2.mono_measure
    (Measure.restrict_mono (nested (by omega : m ≤ m+1)) le_rfl))

/-- Opposite orientations use the random score. For two forward fields the
same estimate follows from spatial Cauchy–Schwarz with factor one. -/
lemma bracket_bound (hψ : Test m B ψ) (hs : 0 < s) {ω : ShellSequence d}
    {X Y Z : ℝ≥0∞} (hX : X < ∞) (hY : Y < ∞) (hZ : Z < ∞) (a : Bool)
    (hp : Signed m β s ν ω X ψ) {g k : Vec d → Vec d}
    (hu : Local m β ν.1 s (coeff ν m false ω) g Y)
    (hv : Local m β ν.1 s (coeff ν m a ω) k Z) :
    |bracket m ν.1 ψ g k| ≤ cost d B * s * Y.toReal * Z.toReal * (if a then X.toReal else 1) := by
  obtain ⟨u,F,he,hu,hy,hu'⟩ := hu
  obtain ⟨v,G,hf,hv,hz,hv'⟩ := hv
  rw [← bracket_congr he hf]
  have hb := hψ.pos
  have ht : 0 ≤ cost d B := by unfold cost; positivity
  cases a with
  | false =>
    simp only [Bool.false_eq_true, ite_false, mul_one]
    exact (forward hψ hs u v).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hu' (by positivity)) hv' (by positivity) (by positivity))
  | true =>
    simp only [ite_true]
    have h := (hp u v F G hu hv).trans (mul_le_mul_left
      (mul_le_mul' (mul_le_mul' (mul_le_mul_left hψ.size _) hy) hz) X)
    rw [← ENNReal.ofReal_toReal hY.ne, ← ENNReal.ofReal_toReal hZ.ne,
      ← ENNReal.ofReal_toReal hX.ne, ← ENNReal.ofReal_mul hb.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    unfold bracket
    rw [mul_left_comm, abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ)^d)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have hl : 3 ^ d * B ≤ cost d B :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    simp only [← mul_assoc]
    gcongr

end SpontaneousStochasticity.BlockExpansion.PairingExpansion
