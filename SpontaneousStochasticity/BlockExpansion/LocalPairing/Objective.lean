module

public import SpontaneousStochasticity.BlockExpansion.Interfaces.Local
import SpontaneousStochasticity.BlockExpansion.LocalPairing.Normalization
import SpontaneousStochasticity.Dirmean.LocalPairing
import Homogenization.Sobolev.PotentialSolenoidalL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Integrability and the energy estimate on the inner pairing cube -/

public section

namespace SpontaneousStochasticity.BlockExpansion.LocalPairing

open Homogenization MeasureTheory Pairing Set
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {r : ℤ} {z : Vec d}

/-- A bounded compactly supported test preserves integrability of the product
of the two weak gradients. -/
theorem integrable_test (u v : H1Function (cube z (r + 1))) {φ : Vec d → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    IntegrableOn (fun x => φ x * vecDot (u.grad x) (v.grad x)) (cube z r) := by
  have hi := integrableOn_vecDot_of_memVectorL2 u.grad_memVectorL2 v.grad_memVectorL2
  exact (hi.mono_set (Dirmean.dirichlet_openCube_mono z (by omega : r ≤ r + 1))).integrable.mul_of_top_right
    (hφ.memLp_top_of_hasCompactSupport hc _)

private theorem test_bound (φ : localPairingTests r (cube z r)) (x : Vec d) (hx : x ∈ cube z r) :
    |pairingTestExtension φ.1 x| ≤ 1 := by
  obtain ⟨ψ, hψ, he⟩ := φ.2
  rw [pairingTestExtension, dite_eq_left (subset_closure hx), he]
  have hb : (⨆ y, ENNReal.ofReal |ψ y|) ≤ 1 :=
    (le_add_right (le_refl (_ : ℝ≥0∞))).trans hψ.2.2.2
  have hh := (le_iSup (fun y => ENNReal.ofReal |ψ y|) x).trans hb
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hh

private theorem average_bound (Q : Set (Vec d)) (hQ : MeasurableSet Q)
    (f g : Vec d → Vec d) (ψ : Vec d → ℝ) (hb : ∀ x ∈ Q, |ψ x| ≤ 1) :
    ENNReal.ofReal |volumeAverage Q (fun x => ψ x * vecDot (f x) (g x))| ≤
      spatialL2 Q (HilbertVec.ofVec ∘ f) * spatialL2 Q (HilbertVec.ofVec ∘ g) := by
  let μ := (volume Q)⁻¹ • volume.restrict Q
  let F := HilbertVec.ofVec ∘ f
  let G := HilbertVec.ofVec ∘ g
  have hcs := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
    (μ := μ) (p := 2) (q := 2) (r := 1) (f := F) (g := G)
    (inner ℝ) 1 (continuous_fst.inner continuous_snd)
    (Filter.Eventually.of_forall fun x => by
      rw [NNReal.coe_one, one_mul]
      exact norm_inner_le_norm (F x) (G x)) zero_lt_one
  rw [ENNReal.coe_one, one_mul] at hcs
  have he (h : Vec d → ℝ) : volumeAverage Q h = ∫ x, h x ∂μ := by
    unfold μ volumeAverage
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [he, ← Real.norm_eq_abs, ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans
    (le_trans ?_ (lintegral_enorm_le_eLpNorm_one.trans hcs))
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem hQ) (volume Q)⁻¹] with x hx
  simp only [F, G, Function.comp_apply, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (hb x hx))

/-- Cauchy–Schwarz on normalized volume gives exactly the product of the
square roots of the two normalized energies on the inner cube. -/
theorem objective_le_energy {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (φ : localPairingTests r (cube z r)) (u v : H1Function (cube z (r + 1))) :
    localPairingObjective ν s (cube z r) φ.1 u v ≤
      energy ν s (cube z r) u.grad * energy ν s (cube z r) v.grad := by
  unfold localPairingObjective energy
  rw [ENNReal.ofReal_mul (div_pos hν hs).le, mul_mul_mul_comm
    (ENNReal.ofReal (Real.sqrt (ν / s))), ← sq, ← ENNReal.ofReal_pow (by positivity),
    Real.sq_sqrt (div_pos hν hs).le]
  exact mul_le_mul_right (average_bound _ (measurable_cube z r) u.grad v.grad _
    (test_bound φ)) _

end SpontaneousStochasticity.BlockExpansion.LocalPairing
