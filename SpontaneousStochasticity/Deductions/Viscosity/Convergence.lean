module

public import SpontaneousStochasticity.Deductions.Viscosity.Representative
import SpontaneousStochasticity.UniformRates.Suprema.Modulus
import SpontaneousStochasticity.Resolvent.Killed.Stream
import all SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
import SpontaneousStochasticity.ViscProc.UniformApproximation

/-! # Continuity of the killed solution under bounded load approximation -/

public section

namespace SpontaneousStochasticity.Deductions.Viscosity

open Filter Homogenization MeasureTheory Pairing PathResults Resolvent Set TopologicalSpace
open DivergenceFormProcess.Form ZeroTraceSobolev UniformRates
open scoped ENNReal Topology Matrix.Norms.Elementwise

variable {d : ℕ} [NeZero d] {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32}
  {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)} {z : Vec d} {r : ℝ}
  {Q : Set (Vec d)}

omit [NeZero d] in
theorem skew (Q : Set (Vec d)) :
    ∀ᵐ x ∂volume.restrict Q, matTranspose (anchoredStream hg j x) = -anchoredStream hg j x :=
  Eventually.of_forall (killed_anchoredStream_skew hg j)

private theorem zero_eq (hQ : IsOpenBoundedConvexDomain Q) {a : ℝ} (ha : 0 ≤ a)
    (F : ScalarL2 Q) :
    let hk := streamBound hQ hg j
    let A := killedSkewResolventLinear hQ ν.2 ha hk F
    killedSkewResolventLinear hQ ν.2 (le_refl 0) hk (F - a • toL2 A) = A := by
  intro hk A
  symm
  apply (killedSkewResolventLinear_weak_iff hQ ν.2 (le_refl 0) hk (skew Q) _ _).mp
  have hw := (killedSkewResolventLinear_weak_iff hQ ν.2 ha hk (skew Q) F A).mpr rfl
  intro v
  rw [zero_mul, zero_add, inner_sub_left, real_inner_smul_left]
  have h := hw v
  linarith

/-- Removing the discount turns a resolvent into the zero-shift
resolvent of its residual scalar load. -/
theorem residual_class (hQ : IsOpenBoundedConvexDomain Q) {a : ℝ} (ha : 0 ≤ a)
    (F : ScalarL2 Q) :
    let hk := streamBound hQ hg j
    let R := killedSkewResolventL2 hQ ν.2 ha hk
    let R₀ := killedSkewResolventL2 hQ ν.2 (le_refl 0) hk
    R₀ (F - a • R F) = R F := by
  intro hk R R₀
  exact congrArg (fun u => toL2 u) (zero_eq (hg := hg) (j := j) (ν := ν) hQ ha F)

/-- The residual is bounded by twice the load bound, also as the
discount decreases to zero. -/
theorem residual_bound (hQ : IsOpenBoundedConvexDomain Q) {a : ℝ} (ha : 0 < a)
    {F : ScalarL2 Q} (hF : MemLp F ∞ (volume.restrict Q)) {B : ℝ≥0∞}
    (hB : B < ⊤) (hb : eLpNorm F ∞ (volume.restrict Q) ≤ B) :
    let R := killedSkewResolventL2 hQ ν.2 ha.le (streamBound hQ hg j)
    let G := F - a • R F
    MemLp G ∞ (volume.restrict Q) ∧ eLpNorm G ∞ (volume.restrict Q) ≤ B + B := by
  intro R G
  obtain ⟨hm, he⟩ := killedSkewResolventL2_linf hQ ν.2 ha (streamBound hQ hg j) F hF
  have hscale : eLpNorm (a • R F : ScalarL2 Q) ∞ (volume.restrict Q) ≤ B := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul a (R F)), eLpNorm_const_smul]
    have hfin : eLpNorm (R F) ∞ (volume.restrict Q) ≠ ⊤ := hm.eLpNorm_ne_top
    have hh : ENNReal.ofReal a * eLpNorm (R F) ∞ (volume.restrict Q) ≤ B := by
      rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hB.ne,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]
      have ht := ENNReal.toReal_mono hB.ne hb
      calc
        a * (eLpNorm (R F) ∞ (volume.restrict Q)).toReal
          ≤ a * (a⁻¹ * (eLpNorm F ∞ (volume.restrict Q)).toReal) :=
            mul_le_mul_of_nonneg_left he ha.le
        _ ≤ B.toReal := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]; exact ht
    simpa [Real.enorm_eq_ofReal_abs, abs_of_pos ha] using hh
  have hG : eLpNorm G ∞ (volume.restrict Q) ≤ B + B := by
    rw [eLpNorm_congr_ae (Lp.coeFn_sub F (a • R F))]
    exact (eLpNorm_sub_le le_top).trans (add_le_add hb hscale)
  exact ⟨hG.trans_lt (ENNReal.add_lt_top.mpr ⟨hB,hB⟩), hG⟩

/-- Uniform L² control at every positive discount follows from the
bounded zero-discount inverse and the energy contraction. -/
theorem class_bound (hQ : IsOpenBoundedConvexDomain Q) {a : ℝ} (ha : 0 < a)
    (F : ScalarL2 Q) :
    let hk := streamBound hQ hg j
    let R := killedSkewResolventL2 hQ ν.2 ha.le hk
    let R₀ := killedSkewResolventL2 hQ ν.2 (le_refl 0) hk
    ‖R F‖ ≤ ‖R₀‖ * (2 * ‖F‖) := by
  intro hk R R₀
  have h := (killedSkewResolventL2_energy hQ ν.2 ha hk F).1
  have hb : ‖a • R F‖ ≤ ‖F‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    calc
      _ ≤ a * (a⁻¹ * ‖F‖) := mul_le_mul_of_nonneg_left h ha.le
      _ = ‖F‖ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  calc
    ‖R F‖ = ‖R₀ (F - a • R F)‖ := congrArg norm (residual_class (ν := ν) hQ ha.le F).symm
    _ ≤ ‖R₀‖ * ‖F - a • R F‖ := R₀.le_opNorm _
    _ ≤ ‖R₀‖ * (2 * ‖F‖) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)

/-- Lemma 3.6 at zero discount gives a common modulus for a bounded
family of scalar residual loads. -/
theorem zero_holder (hd : 2 ≤ d) (hr : 0 < r) {B : ℝ≥0∞} (hB : B < ⊤) :
    let Q := openCube z r
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (F : ScalarL2 Q), MemLp F ∞ (volume.restrict Q) →
        eLpNorm F ∞ (volume.restrict Q) ≤ B →
        ∃ w : C(closure Q, ℝ),
          killedSkewResolventL2 (killed_openCube_domain z r) ν.2 (le_refl 0)
            (streamBound (killed_openCube_domain z r) hg j) F =ᵐ[volume.restrict Q]
            pairingClosedMapExtension w ∧
          pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension w) ≤ ENNReal.ofReal C := by
  intro Q
  let hQ := killed_openCube_domain z r
  let k := anchoredStream hg j
  let hk := streamBound hQ hg j
  obtain ⟨D, hD⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (killed_anchoredStream_continuous hg j).continuousOn
  obtain ⟨α, C, ha, hC, hreg⟩ := (regularity d hd).1 ν.1 D r ν.2 hr
  refine ⟨α, C * (B.toReal + 1), ha.1, by positivity, ?_⟩
  intro F hF hb
  let A := killedSkewResolventLinear hQ ν.2 (le_refl 0) hk F
  have hzero : MemLp (⇑(0 : HilbertVectorL2 Q)) ∞ (volume.restrict Q) :=
    MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  have hz : matTranspose (0 : Mat d) = -0 := by rw [neg_zero]; rfl
  have hw : solvesDirichlet ν k F 0 A := by
    intro v
    have h := (killedSkewResolventLinear_weak_iff hQ ν.2 (le_refl 0) hk (skew Q) F A).mpr rfl v
    simpa only [zero_mul, zero_add, inner_zero_left, sub_zero] using h
  have hosc : ∀ᵐ x ∂volume.restrict Q, ‖k x - (0 : Mat d)‖ ≤ D := by
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    simpa only [sub_zero] using hD x (subset_closure hx)
  obtain ⟨w, -, he, hh⟩ := hreg z ν le_rfl k hk (skew Q)
    ⟨0, hz, hosc⟩ F 0 hF hzero A hw
  refine ⟨w, he, le_trans le_add_self (hh.trans ?_)⟩
  rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero, add_zero,
    ENNReal.ofReal_mul hC.le]
  have hbb : B ≤ ENNReal.ofReal (B.toReal + 1) :=
    calc
      B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  exact mul_le_mul_right (hb.trans hbb) _

/-- Uniformly bounded residual loads converging in L² have uniformly
convergent representatives on the closed cube. -/
theorem zero_convergence (hd : 2 ≤ d) (hr : 0 < r)
    {F : ℕ → ScalarL2 (openCube z r)} {f : ScalarL2 (openCube z r)}
    {v : ℕ → Vec d → ℝ} {w : Vec d → ℝ} {B : ℝ≥0∞} (hB : B < ⊤)
    (hF : ∀ n, MemLp (F n) ∞ (volume.restrict (openCube z r)))
    (hb : ∀ n, eLpNorm (F n) ∞ (volume.restrict (openCube z r)) ≤ B)
    (hv : ∀ n, Continuous (v n)) (hw : Continuous w)
    (he : ∀ n, killedSkewResolventL2 (killed_openCube_domain z r) ν.2 (le_refl 0)
        (streamBound (killed_openCube_domain z r) hg j) (F n) =ᵐ[volume.restrict (openCube z r)] v n)
    (hew : killedSkewResolventL2 (killed_openCube_domain z r) ν.2 (le_refl 0)
        (streamBound (killed_openCube_domain z r) hg j) f =ᵐ[volume.restrict (openCube z r)] w)
    (ht : Tendsto F atTop (𝓝 f)) :
    TendstoUniformlyOn v w atTop (closure (openCube z r)) := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  let R := killedSkewResolventL2 hQ ν.2 (le_refl 0) (streamBound hQ hg j)
  obtain ⟨α, C, ha, hC, hreg⟩ := zero_holder (hg := hg) (j := j) (ν := ν) hd hr hB
  choose W hW hWmod using fun n => hreg (F n) (hF n) (hb n)
  have heq (n : ℕ) : EqOn (v n) (pairingClosedMapExtension (W n)) (closure Q) := by
    have hh := Measure.eqOn_open_of_ae_eq ((he n).symm.trans (hW n)) hQ.isOpen
      (hv n).continuousOn ((continuousOn_pairingClosedMapExtension _).mono subset_closure)
    exact hh.of_subset_closure (hv n).continuousOn (continuousOn_pairingClosedMapExtension _)
      subset_closure Subset.rfl
  refine ViscProc.viscProc_tendstoUniformlyOn_of_tendstoInMeasure (μ := volume) hQ.isOpen
    hQ.isBoundedDomain.isBounded.isCompact_closure ?_ hw.continuousOn ?_
  · intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Suprema.common_radius x ha hC hε
    refine ⟨δ, hδ, fun y hy n => ?_⟩
    rw [heq n x.2, heq n y.2, pairingClosedMapExtension, dite_eq_left x.2,
      pairingClosedMapExtension, dite_eq_left y.2, dist_comm, Real.dist_eq]
    exact hmod _ (hWmod n) y hy
  · exact TendstoInMeasure.congr he hew (tendstoInMeasure_of_tendsto_Lp
      (R.continuous.continuousAt.tendsto.comp ht))

end SpontaneousStochasticity.Deductions.Viscosity
