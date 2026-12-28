module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Continuity.Loads
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.DivergenceDeGiorgiBound
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.MeasurableRepresentative

/-! # A global essential bound on the zero extension -/

public section

namespace SpontaneousStochasticity.UniformRates.Continuity

open Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {Q : Set (Vec d)} {k : CoeffField d}

/-- A single measurable representative gives ellipticity certificates
simultaneously for all positive viscosities. -/
theorem ellipticVersion (hQ : MeasurableSet Q) (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x) :
    ∃ b : CoeffField d, b =ᵐ[volume.restrict Q] k ∧
      ∀ ν > (0 : ℝ), ∃ T, IsEllipticFieldOn ν T Q (fun x => ν • (1 : Mat d) + b x) := by
  let k₀ := hk.aestronglyMeasurable.mk k
  let M := lpNorm k ∞ (volume.restrict Q)
  have he : ∀ᵐ x ∂volume.restrict Q,
      k x = k₀ x ∧ matTranspose (k x) = -k x ∧ ‖k x‖ ≤ M :=
    hk.aestronglyMeasurable.ae_eq_mk.and (hs.and (ae_le_lpNorm_exponent_top hk))
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  let b := Nᶜ.indicator k₀
  have hb (x : Vec d) : matTranspose (b x) = -b x ∧ ‖b x‖ ≤ M := by
    by_cases hx : x ∈ Nᶜ
    · have h : k x = k₀ x ∧ matTranspose (k x) = -k x ∧ ‖k x‖ ≤ M :=
        by_contra fun hh => hx (hN hh)
      rw [show b x = k₀ x from indicator_of_mem hx _, ← h.1]
      exact h.2
    · rw [show b x = 0 from indicator_of_notMem hx _, neg_zero, norm_zero]
      exact ⟨Matrix.transpose_zero, lpNorm_nonneg⟩
  refine ⟨b, ?_, ?_⟩
  · have hn' : ∀ᵐ x ∂volume.restrict Q, x ∉ N := by simpa [ae_iff] using hn
    filter_upwards [hn', he] with x hx hx'
    exact (indicator_of_mem (show x ∈ Nᶜ from hx) k₀).trans hx'.1.symm
  intro ν hν
  have hc : IsCompact {A : Mat d | ∀ i j, A i j ∈ Icc (-M) M} := isCompact_Icc.matrix
  have hcont : Continuous (fun A : Mat d => HilbertVec.applyMat A) :=
    matrixToHilbertOperator.continuous
  obtain ⟨T, hT⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨(ν ^ 2 + T ^ 2) / ν, ?_, fun x _ =>
    isEllipticMatrix_of_symmPart_eq_of_opNorm_le hν (killed_viscous_symmPart (hb x).1 ν) ?_⟩
  · have hsm : StronglyMeasurable b :=
      hk.aestronglyMeasurable.stronglyMeasurable_mk.indicator hm.compl
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have hc : Continuous (fun A : Mat d => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (measurable_const.add (hc.comp_stronglyMeasurable hsm).measurable).ite hQ measurable_const
  · change ‖HilbertVec.applyMat (ν • (1 : Mat d) + b x - ν • (1 : Mat d))‖ ≤ _
    rw [add_comm, add_sub_cancel_right]
    apply hT
    intro i j
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans (hb x).2

private theorem weakLift {b : CoeffField d} (he : b =ᵐ[volume.restrict Q] k)
    {G : HilbertVectorL2 Q} {u : H10Function Q}
    (hu : solvesDirichlet 1 k 0 G (ofH10Function u)) :
    IsZeroTraceDirichletRhsWeakSolution (fun x => (1 : ℝ) • (1 : Mat d) + b x)
      Q u (fun x => -(G x).toVec) := by
  intro φ
  have h := hu (ofH10Function φ)
  have he' := he.mono fun _ hx => congrArg (fun A => (1 : ℝ) • (1 : Mat d) + A) hx
  rw [← killed_coefficientPairing_congr he', killed_coefficientPairing_lifts,
    inner_zero_left, zero_sub, vectorTest, ← integral_neg] at h
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  simp [vecDot, Finset.sum_neg_distrib]

/-- The dimensional De Giorgi estimate controls the initial interval
uniformly in the skew part of the normalized coefficient. -/
theorem initialBound [NeZero d] (hd : 2 ≤ d) {L : ℝ} (hL : 0 < L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : Vec d),
      let Q := openCube z L
      ∀ k : CoeffField d, MemLp k ∞ (volume.restrict Q) →
        (∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x) →
      ∀ (G : HilbertVectorL2 Q) (A : ℝ), 0 ≤ A →
        (∀ᵐ x ∂volume.restrict Q, ‖G x‖ ≤ A) →
      ∀ u : ZeroTraceSobolev Q, solvesDirichlet 1 k 0 G u →
        ∀ᵐ x ∂volume, |Q.indicator (fun y => toL2 u y) x| ≤ D * A := by
  obtain ⟨C, hC, hbound⟩ := DivergenceFormProcess.Regularity.exists_deGiorgi_bound_constant hd
  refine ⟨C * L * (Real.sqrt d / 1), by positivity, ?_⟩
  intro z Q
  have hQ := killed_openCube_domain z L
  have hcube : axisCube (fun i => z i - L / 2) L = Q := by
    unfold Q openCube axisCube
    congr 1
    funext i
    congr 1
    ring
  have h := hbound (fun i => z i - L / 2) L hL
  rw [hcube] at h
  intro k hk hs G A hA hG u hu
  obtain ⟨b, he, hell⟩ := ellipticVersion hQ.isOpen.measurableSet hk hs
  obtain ⟨T, ht⟩ := hell 1 one_pos
  obtain ⟨v, rfl⟩ := killed_exists_h10_lift hQ u
  obtain ⟨w, hw, hwv, hs'⟩ :=
    IsZeroTraceDirichletRhsWeakSolution.exists_measurableH10Rep hQ (weakLift he hu)
  have hg : MemVectorL2 Q (fun x => -(G x).toVec) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap.comp_memLp'
      (Lp.memLp G)).neg
  have hb := h _ 1 T one_pos ht w _ hs' hw hg A hA (by
    filter_upwards [hG] with x hx
    rw [vecNormSq, ← HilbertVec.norm_sq_ofVec, Real.sqrt_sq (norm_nonneg _)]
    change ‖-(G x)‖ ≤ A
    rwa [norm_neg])
  rw [toL2_ofH10Function, mul_assoc (C * L)]
  have hae : ∀ᵐ y ∂volume.restrict Q, |v.toH1Function.toScalarL2 y| ≤
      C * L * (Real.sqrt d / 1 * A) := by
    filter_upwards [hb, hwv, v.toH1Function.coeFn_toScalarL2] with x hx hx' hx''
    rwa [hx'', ← hx']
  filter_upwards [(ae_restrict_iff' hQ.isOpen.measurableSet).mp hae] with x hx
  by_cases hx' : x ∈ Q
  · rw [indicator_of_mem hx']; exact hx hx'
  · rw [indicator_of_notMem hx', abs_zero]; positivity

end SpontaneousStochasticity.UniformRates.Continuity
