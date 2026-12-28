module

public import SpontaneousStochasticity.Resolvent.Killed.Operator
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import Mathlib.Analysis.Matrix.Normed

/-!
# Killed resolvents for essentially bounded skew coefficients

A measurable pointwise bounded version supplies ABK's ellipticity
certificate. The equation and operator depend only on the almost-everywhere
class of the coefficient.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open ZeroTraceSobolev
open scoped ENNReal Matrix.Norms.Elementwise RealInnerProductSpace

variable {d : ℕ} {Q : Set (Vec d)} {k : CoeffField d} {nu lam : ℝ}

private noncomputable def killedBoundedSkewVersion (hk : MemLp k ∞ (volume.restrict Q)) :
    CoeffField d :=
  open Classical in
  fun x =>
    let A := hk.aestronglyMeasurable.mk k x
    if matTranspose A = -A ∧ ‖A‖ ≤ (eLpNorm k ∞ (volume.restrict Q)).toReal
    then A else 0

private theorem killedBoundedSkewVersion_ae (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x) :
    killedBoundedSkewVersion hk =ᵐ[volume.restrict Q] k := by
  filter_upwards [hk.aestronglyMeasurable.ae_eq_mk, hs,
    ae_le_eLpNormEssSup (f := k) (μ := volume.restrict Q)] with x he hx hn
  have hn' : ‖k x‖ ≤ (eLpNorm k ∞ (volume.restrict Q)).toReal := by
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hk.eLpNorm_ne_top
      (by rwa [eLpNorm_exponent_top hk.aestronglyMeasurable])
  simp only [killedBoundedSkewVersion, ← he, hx, hn', and_self, ite_true]

private theorem killedBoundedSkewVersion_spec (hk : MemLp k ∞ (volume.restrict Q)) :
    (∀ x, matTranspose (killedBoundedSkewVersion hk x) = -killedBoundedSkewVersion hk x) ∧
    (∀ x, ‖killedBoundedSkewVersion hk x‖ ≤ (eLpNorm k ∞ (volume.restrict Q)).toReal) ∧
    Measurable (killedBoundedSkewVersion hk) := by
  classical
  let k₀ := hk.aestronglyMeasurable.mk k
  let M := (eLpNorm k ∞ (volume.restrict Q)).toReal
  let S := {x | matTranspose (k₀ x) = -k₀ x ∧ ‖k₀ x‖ ≤ M}
  have hsm : StronglyMeasurable k₀ := hk.aestronglyMeasurable.stronglyMeasurable_mk
  have hmij (i j : Fin d) : Measurable (fun x => k₀ x i j) := by
    have hc : Continuous (fun A : Mat d => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hc.comp_stronglyMeasurable hsm).measurable
  have hm : Measurable k₀ := measurable_pi_iff.2 fun i => measurable_pi_iff.2 (hmij i)
  have hnorm : Measurable (fun x => ‖k₀ x‖) :=
    ((show Continuous (fun A : Fin d → Fin d → ℝ => ‖A‖) from continuous_norm).measurable.comp hm)
  have hS : MeasurableSet S := by
    have heq : S = {x | ∀ i j, k₀ x j i = -k₀ x i j} ∩ {x | ‖k₀ x‖ ≤ M} := by
      ext x
      exact and_congr_left' ⟨fun h i j => congrArg (fun A : Mat d => A i j) h,
        fun h => Matrix.ext h⟩
    simp only [heq, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hmij j i) (hmij i j).neg).inter
      (measurableSet_le hnorm (measurable_const (a := M)))
  have he : killedBoundedSkewVersion hk = S.piecewise k₀ (fun _ => 0) := rfl
  refine ⟨?_, ?_, he ▸ hm.piecewise hS measurable_const⟩
  · intro x
    by_cases hx : x ∈ S
    · simpa only [he, Set.piecewise_eq_of_mem S k₀ _ hx] using hx.1
    · rw [he, Set.piecewise_eq_of_notMem S k₀ _ hx, neg_zero]
      exact Matrix.transpose_zero
  · intro x
    by_cases hx : x ∈ S
    · simpa only [he, Set.piecewise_eq_of_mem S k₀ _ hx] using hx.2
    · rw [he, Set.piecewise_eq_of_notMem S k₀ _ hx, norm_zero]
      exact ENNReal.toReal_nonneg

private noncomputable def killedSkewBound (d : ℕ) (M : ℝ) : ℝ :=
  sSup ((fun A : Mat d => ‖HilbertVec.applyMat A‖) ''
    {A : Mat d | ∀ i j, A i j ∈ Set.Icc (-M) M})

private theorem killedSkewBound_spec {M : ℝ} {A : Mat d} (hA : ‖A‖ ≤ M) :
    ‖HilbertVec.applyMat A‖ ≤ killedSkewBound d M := by
  have hc : IsCompact {A : Mat d | ∀ i j, A i j ∈ Set.Icc (-M) M} := isCompact_Icc.matrix
  have hm : Continuous (fun A : Mat d => ‖HilbertVec.applyMat A‖) :=
    matrixToHilbertOperator.continuous.norm
  apply le_csSup (hc.image hm).bddAbove
  refine ⟨A, fun i j => ?_, rfl⟩
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (Matrix.norm_entry_le_entrywise_sup_norm A).trans hA

private theorem killedPointwiseSkew_elliptic (hQ : MeasurableSet Q) (hnu : 0 < nu)
    (hs : ∀ x, matTranspose (k x) = -k x) (hm : Measurable k)
    {M : ℝ} (hM : ∀ x, ‖k x‖ ≤ M) :
    IsEllipticFieldOn nu ((nu ^ 2 + killedSkewBound d M ^ 2) / nu) Q
      (fun x => nu • (1 : Mat d) + k x) := by
  classical
  refine ⟨?_, fun x _ => isEllipticMatrix_of_symmPart_eq_of_opNorm_le hnu
    (killed_viscous_symmPart (hs x) nu) ?_⟩
  · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    have h := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)
    exact (measurable_const.add h).ite hQ measurable_const
  · change ‖HilbertVec.applyMat (nu • (1 : Mat d) + k x - nu • (1 : Mat d))‖ ≤ _
    rw [add_comm (nu • (1 : Mat d)), add_sub_cancel_right]
    exact killedSkewBound_spec (hM x)

private theorem killedBoundedSkewVersion_elliptic (hQ : MeasurableSet Q) (hnu : 0 < nu)
    (hk : MemLp k ∞ (volume.restrict Q)) :
    let M := killedSkewBound d (eLpNorm k ∞ (volume.restrict Q)).toReal
    IsEllipticFieldOn nu ((nu ^ 2 + M ^ 2) / nu) Q
      (fun x => nu • (1 : Mat d) + killedBoundedSkewVersion hk x) := by
  obtain ⟨hs, hnorm, hm⟩ := killedBoundedSkewVersion_spec hk
  exact killedPointwiseSkew_elliptic hQ hnu hs hm hnorm

/-- The coefficient pairing is invariant under almost-everywhere equality
of the matrix fields. -/
theorem killed_coefficientPairing_congr {a b : CoeffField d}
    (hab : a =ᵐ[volume.restrict Q] b) (F G : HilbertVectorL2 Q) :
    coefficientPairing a Q F G = coefficientPairing b Q F G := by
  apply integral_congr_ae
  filter_upwards [hab] with x hx
  rw [hx]

/-- Existence and uniqueness for the full variational equation with an essentially bounded
skew field and square-integrable scalar and divergence loads. -/
theorem existsUnique_killedWeak_essBounded [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (f : ScalarL2 Q) (G : HilbertVectorL2 Q) :
    ∃! u : ZeroTraceSobolev Q, ∀ v : ZeroTraceSobolev Q,
      lam * inner ℝ (toL2 u) (toL2 v) +
        coefficientPairing (fun x => nu • (1 : Mat d) + k x) Q (gradient u) (gradient v) =
          inner ℝ f (toL2 v) - inner ℝ G (gradient v) := by
  have he := (killedBoundedSkewVersion_ae hk hs).mono fun _ hx =>
    congrArg (fun A => nu • (1 : Mat d) + A) hx
  have hEll := killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hnu hk
  have h := existsUnique_killedLoadSolution hQ hnu hlam hEll f G
  simpa only [killed_coefficientPairing_congr he] using h

/-- The scalar resolvent for an essentially bounded skew field, acting into
the Sobolev carrier. -/
noncomputable def killedSkewResolventLinear [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hk : MemLp k ∞ (volume.restrict Q)) :
    ScalarL2 Q →L[ℝ] ZeroTraceSobolev Q :=
  killedResolventLinear hQ hnu hlam
    (killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hnu hk)

theorem killedSkewResolventLinear_weak_iff [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (f : ScalarL2 Q) (u : ZeroTraceSobolev Q) :
    IsAlphaShiftedWeakSolution (fun x => nu • (1 : Mat d) + k x) Q lam f u ↔
      u = killedSkewResolventLinear hQ hnu hlam hk f := by
  have he := (killedBoundedSkewVersion_ae hk hs).mono fun _ hx =>
    congrArg (fun A => nu • (1 : Mat d) + A) hx
  simp only [killedSkewResolventLinear, ← killedResolventLinear_weak_iff,
    IsAlphaShiftedWeakSolution, killed_coefficientPairing_congr he]

/-- The L² realization of the resolvent for an essentially bounded skew field. -/
noncomputable def killedSkewResolventL2 [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hk : MemLp k ∞ (volume.restrict Q)) :
    ScalarL2 Q →L[ℝ] ScalarL2 Q :=
  toL2.comp (killedSkewResolventLinear hQ hnu hlam hk)

private theorem killedSkewResolventLinear_eq_of_cert [NeZero d]
    (hQ : IsOpenBoundedConvexDomain Q) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    {a : CoeffField d} {A : ℝ}
    (hEll : IsEllipticFieldOn nu A Q a)
    (ha : a =ᵐ[volume.restrict Q] fun x => nu • (1 : Mat d) + k x) :
    killedResolventLinear hQ hnu hlam hEll = killedSkewResolventLinear hQ hnu hlam hk := by
  ext f : 1
  apply (killedSkewResolventLinear_weak_iff hQ hnu hlam hk hs f _).1
  have hw := (killedResolventLinear_weak_iff hQ hnu hlam hEll f _).2 rfl
  simpa only [IsAlphaShiftedWeakSolution, killed_coefficientPairing_congr ha] using hw

private theorem killedBoundedSkewVersion_transpose [NeZero d]
    (hQ : IsOpenBoundedConvexDomain Q) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x) :
    ∃ B, ∃ hEll : IsEllipticFieldOn nu B Q
        (fun x => nu • (1 : Mat d) - killedBoundedSkewVersion hk x),
      killedResolventLinear hQ hnu hlam hEll = killedSkewResolventLinear hQ hnu hlam hk.neg := by
  obtain ⟨hs', hnorm, hm⟩ := killedBoundedSkewVersion_spec hk
  let kT : CoeffField d := fun x => -killedBoundedSkewVersion hk x
  have hskew (x : Vec d) : matTranspose (kT x) = -kT x := by
    change Matrix.transpose (-killedBoundedSkewVersion hk x) = -_
    rw [Matrix.transpose_neg, ← matTranspose, hs']
  have hmT : Measurable kT := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)).neg
  have hbound (x : Vec d) : ‖kT x‖ ≤ (eLpNorm k ∞ (volume.restrict Q)).toReal := by
    simpa only [kT, norm_neg] using hnorm x
  have hEll := killedPointwiseSkew_elliptic hQ.isOpen.measurableSet hnu hskew hmT hbound
  have hEll' : IsEllipticFieldOn nu
      ((nu ^ 2 + killedSkewBound d (eLpNorm k ∞ (volume.restrict Q)).toReal ^ 2) / nu) Q
      (fun x => nu • (1 : Mat d) - killedBoundedSkewVersion hk x) := by
    simpa only [sub_eq_add_neg, kT] using hEll
  have hst : ∀ᵐ x ∂volume.restrict Q, matTranspose ((-k) x) = -(-k) x := by
    filter_upwards [hs] with x hx
    change Matrix.transpose (-k x) = - -k x
    rw [Matrix.transpose_neg, ← matTranspose, hx]
  have hae : (fun x => nu • (1 : Mat d) - killedBoundedSkewVersion hk x) =ᵐ[volume.restrict Q]
      fun x => nu • (1 : Mat d) + (-k) x := by
    filter_upwards [killedBoundedSkewVersion_ae hk hs] with x hx
    change nu • (1 : Mat d) - killedBoundedSkewVersion hk x = nu • (1 : Mat d) + -k x
    rw [hx, sub_eq_add_neg]
  exact ⟨_, hEll', killedSkewResolventLinear_eq_of_cert hQ hnu hlam hk.neg hst hEll' hae⟩

/-- Lemma 3.4(i): the adjoint of the killed resolvent. -/
theorem killedSkewResolventL2_adjoint [NeZero d]
    (hQ : IsOpenBoundedConvexDomain Q) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x) :
    ContinuousLinearMap.adjoint (killedSkewResolventL2 hQ hnu hlam hk) =
      killedSkewResolventL2 hQ hnu hlam hk.neg := by
  obtain ⟨_, hEllT, hT⟩ := killedBoundedSkewVersion_transpose hQ hnu hlam hk hs
  have hEll := killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hnu hk
  change ContinuousLinearMap.adjoint (killedResolventL2 hQ hnu hlam hEll) = _
  rw [killedResolventL2_adjoint hQ hnu hlam
    (Filter.Eventually.of_forall (killedBoundedSkewVersion_spec hk).1) hEll hEllT]
  change toL2.comp (killedResolventLinear hQ hnu hlam hEllT) = _
  rw [hT]
  rfl

/-- Lemma 3.4(ii): the energy bound and the maximum bound for the killed resolvent. -/
theorem killedSkewResolventL2_energy [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 < lam) (hk : MemLp k ∞ (volume.restrict Q)) (f : ScalarL2 Q) :
    ‖killedSkewResolventL2 hQ hnu hlam.le hk f‖ ≤ lam⁻¹ * ‖f‖ ∧
      nu * ‖gradient (killedSkewResolventLinear hQ hnu hlam.le hk f)‖ ^ 2 ≤
        (4 * lam)⁻¹ * ‖f‖ ^ 2 := by
  exact killedResolventL2_energy hQ hnu hlam
    (Filter.Eventually.of_forall (killedBoundedSkewVersion_spec hk).1)
    (killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hnu hk) f

/-- Lemma 3.4(iii): the killed resolvent is bounded by the supremum of the load. -/
theorem killedSkewResolventL2_linf [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 < lam) (hk : MemLp k ∞ (volume.restrict Q))
    (f : ScalarL2 Q) (hf : MemLp f ∞ (volume.restrict Q)) :
    let u := killedSkewResolventL2 hQ hnu hlam.le hk f
    MemLp u ∞ (volume.restrict Q) ∧ (eLpNorm u ∞ (volume.restrict Q)).toReal ≤
      lam⁻¹ * (eLpNorm f ∞ (volume.restrict Q)).toReal :=
  killedResolventL2_linf hQ hnu hlam
    (Filter.Eventually.of_forall (killedBoundedSkewVersion_spec hk).1)
    (killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hnu hk) f hf

/-- Lemma 3.4(iii): the killed resolvent preserves nonnegative functions. -/
theorem killedSkewResolventL2_nonneg [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (hk : MemLp k ∞ (volume.restrict Q))
    (f : ScalarL2 Q) (hf : ∀ᵐ x ∂volume.restrict Q, 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict Q, 0 ≤ killedSkewResolventL2 hQ hnu hlam hk f x :=
  killedResolventL2_nonneg hQ hnu hlam
    (Filter.Eventually.of_forall (killedBoundedSkewVersion_spec hk).1)
    (killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hnu hk) f hf

/-- Lemma 3.4(iii): the killed resolvent of a nonnegative function increases with the domain. -/
theorem killedSkewResolventL2_domain_mono [NeZero d] {V : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) (hV : IsOpenBoundedConvexDomain V)
    (hVne : V.Nonempty) (hVQ : V ⊆ Q) (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (f : ScalarL2 Q) (hf : ∀ᵐ x ∂volume.restrict Q, 0 ≤ f x) :
    let hkV := hk.mono_measure (Measure.restrict_mono_set volume hVQ)
    let hfV := (Lp.memLp f).mono_measure (Measure.restrict_mono_set volume hVQ)
    let u := killedSkewResolventL2 hQ hnu hlam hk f
    let v := killedSkewResolventL2 hV hnu hlam hkV (hfV.toLp f)
    ∀ᵐ x ∂volume.restrict V, 0 ≤ v x ∧ v x ≤ u x := by
  let hkV := hk.mono_measure (Measure.restrict_mono_set volume hVQ)
  obtain ⟨hs', hnorm, hm⟩ := killedBoundedSkewVersion_spec hk
  let hEllQ := killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hnu hk
  let hEllV := killedPointwiseSkew_elliptic hV.isOpen.measurableSet hnu hs' hm hnorm
  have he := (killedBoundedSkewVersion_ae hk hs).mono fun _ hx =>
    congrArg (fun A => nu • (1 : Mat d) + A) hx
  have hVeq := killedSkewResolventLinear_eq_of_cert hV hnu hlam hkV
    (ae_restrict_of_ae_restrict_of_subset hVQ hs) hEllV
    (ae_restrict_of_ae_restrict_of_subset hVQ he)
  have h := killedResolventL2_domain_mono hQ hV hVne hVQ hnu hlam
    (Filter.Eventually.of_forall hs') hEllQ hEllV f hf
  have hQeq : killedResolventL2 hQ hnu hlam hEllQ = killedSkewResolventL2 hQ hnu hlam hk := rfl
  have hEq : killedResolventL2 hV hnu hlam hEllV = killedSkewResolventL2 hV hnu hlam hkV := by
    change toL2.comp (killedResolventLinear hV hnu hlam hEllV) =
      toL2.comp (killedSkewResolventLinear hV hnu hlam hkV)
    rw [hVeq]
  rw [hQeq, hEq] at h
  exact h

/-- Lemma 3.4(iv): the identity for two viscosities. -/
theorem killedSkewResolventL2_twoViscosity [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    {mu : ℝ} (hnu : 0 < nu) (hmu : 0 < mu) (hlam : 0 ≤ lam)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (f g : ScalarL2 Q) :
    inner ℝ g (killedSkewResolventL2 hQ hnu hlam hk f - killedSkewResolventL2 hQ hmu hlam hk f) =
      -(nu - mu) * inner ℝ (gradient (killedSkewResolventLinear hQ hmu hlam hk.neg g))
        (gradient (killedSkewResolventLinear hQ hnu hlam hk f)) := by
  obtain ⟨_, hEllT, hT⟩ := killedBoundedSkewVersion_transpose hQ hmu hlam hk hs
  have h := killedResolventL2_twoViscosity hQ hnu hmu hlam
    (Filter.Eventually.of_forall (killedBoundedSkewVersion_spec hk).1)
    (killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hnu hk)
    (killedBoundedSkewVersion_elliptic hQ.isOpen.measurableSet hmu hk) hEllT f g
  rwa [hT] at h

end SpontaneousStochasticity.Resolvent
