module

public import SpontaneousStochasticity.Pairing.SolutionLimit
public import SpontaneousStochasticity.Pairing.CountableTests
import SpontaneousStochasticity.Pairing.ObjectiveLimit
import SpontaneousStochasticity.Pairing.RandomScore

/-! # Upper semicontinuity of the fixed-test score -/

public section

namespace SpontaneousStochasticity.Pairing

open Homogenization Filter Set MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ}

/-- The fixed-test score is upper semicontinuous in the uniform topology on
the continuous skew coefficient. -/
theorem upperSemicontinuous_localPairingFixedTest (r : ℤ) (z : Vec d) {β ν s : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / 2) (hν : 0 < ν) (hs : 0 < s)
    (φ : localPairingTests r (openCube z ((3 : ℝ) ^ r))) :
    UpperSemicontinuous (fun k => localPairingFixedTest r β ν s z k φ.1) := by
  classical
  let : CompactSpace (closure (openCube z ((3 : ℝ) ^ (r + 1)))) :=
    compactSpace_pairingCubeClosure z (r + 1)
  let : PseudoMetricSpace (Mat d) := inferInstanceAs (PseudoMetricSpace (Fin d → Fin d → ℝ))
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro b
  apply isSeqClosed_iff_isClosed.mp
  intro k K hkb hk
  change b ≤ localPairingFixedTest r β ν s z K φ.1
  by_contra! hbad
  obtain ⟨t, hlt, htb⟩ := exists_between hbad
  have hp (n : ℕ) :
      ∃ (u : LocalPairingSolution r β ν s (k n))
        (v : LocalPairingSolution r β ν s (pairingAdjoint (k n))),
        t < localPairingObjective ν s (openCube z ((3 : ℝ) ^ r)) φ.1 u.1.1 v.1.1 := by
    have hn : t < localPairingFixedTest r β ν s z (k n) φ.1 := htb.trans_le (hkb n)
    exact (lt_iSup_iff.mp hn).imp fun u hu => lt_iSup_iff.mp hu
  choose u v huv using hp
  obtain ⟨p, σ, hσ, hu⟩ :=
    exists_pairing_solution_gradient_subsequence r z hβ₀ hβ hν hs k K hk u
  have hka : Tendsto (fun n => pairingAdjoint (k (σ n))) atTop (𝓝 (pairingAdjoint K)) :=
    (pairing_continuous_adjoint.tendsto K).comp (hk.comp hσ.tendsto_atTop)
  obtain ⟨q, τ, hτ, hv⟩ := exists_pairing_solution_gradient_subsequence r z hβ₀ hβ hν hs
    (fun n => pairingAdjoint (k (σ n))) (pairingAdjoint K) hka (fun n => v (σ n))
  have hQ := (Trace.trace_openCube_domain z ((3 : ℝ) ^ r)).isOpen
  have he := tendsto_localPairingObjective_of_inner_grad hQ (localPairing_inner_subset_outer r z) ν s r φ
    (fun n => (u (σ (τ n))).1.1) (fun n => (v (σ (τ n))).1.1) p.1.1 q.1.1
    (hu.comp hτ.tendsto_atTop) hv
  have ht := ge_of_tendsto' he (fun n => (huv (σ (τ n))).le)
  exact (not_le_of_gt hlt) (ht.trans (le_iSup_of_le p (le_iSup_of_le q le_rfl)))

/-- The supremum over all tests is Borel in the continuous skew coefficient. -/
theorem measurable_localPairingScore (r : ℤ) (z : Vec d) {β ν s : ℝ}
    (hβ₀ : 0 ≤ β) (hβ : β < 1 / 2) (hν : 0 < ν) (hs : 0 < s) :
    Measurable (localPairingScore r β ν s z) :=
  measurable_localPairingScore_of_upperSemicontinuous_fixedTest r β ν s z
    (upperSemicontinuous_localPairingFixedTest r z hβ₀ hβ hν hs)

end SpontaneousStochasticity.Pairing
