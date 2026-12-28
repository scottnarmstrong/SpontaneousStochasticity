module

public import SpontaneousStochasticity.UniformRates.Interfaces.Continuity
import SpontaneousStochasticity.UniformRates.Continuity.Estimate
import SpontaneousStochasticity.UniformRates.Continuity.Bound
import all SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
import SpontaneousStochasticity.Resolvent.Killed.LocalUniformLimit
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Joint continuity for bounded measurable skew coefficients -/

public section

namespace SpontaneousStochasticity.UniformRates.Continuity

open Homogenization MeasureTheory Resolvent Set Pairing Filter Topology
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {Q : Set (Vec d)} {k : CoeffField d} {lam : ℝ}

/-- The Sobolev solution depends continuously on viscosity for every
nonnegative discount. -/
theorem continuousClass [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hlam : 0 ≤ lam) (f : ScalarL2 Q) :
    Continuous (fun ν : Ioi (0 : ℝ) => killedSkewResolventLinear hQ ν.2 hlam hk f) := by
  obtain ⟨b, he, hell⟩ := ellipticVersion hQ.isOpen.measurableSet hk hs
  let F (p : Ioi (0 : ℝ) × ScalarL2 Q) := killedSkewResolventLinear hQ p.1.2 hlam hk p.2
  have hw (p : Ioi (0 : ℝ) × ScalarL2 Q) :
      IsAlphaShiftedWeakSolution (fun x => (p.1 : ℝ) • (1 : Mat d) + b x) Q lam p.2 (F p) := by
    intro v
    have h := (killedSkewResolventLinear_weak_iff hQ p.1.2 hlam hk hs p.2 (F p)).mpr rfl v
    rw [killed_coefficientPairing_congr
      (he.mono fun _ hx => congrArg (fun A => (p.1 : ℝ) • (1 : Mat d) + A) hx)]
    exact h
  exact (killed_weakFamily_continuous_class hQ hlam hell F hw).comp
    (continuous_id.prodMk (continuous_const (y := f)))

/-- Moving the discount to the right costs at most twice the load norm. -/
theorem residual [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hk : MemLp k ∞ (volume.restrict Q))
    (hs : ∀ᵐ x ∂volume.restrict Q, matTranspose (k x) = -k x)
    (hlam : 0 ≤ lam) (f : ScalarL2 Q) (hf : MemLp f ∞ (volume.restrict Q))
    (ν : Ioi (0 : ℝ)) :
    let μ := volume.restrict Q
    ∃ r : ScalarL2 Q, MemLp r ∞ μ ∧ eLpNorm r ∞ μ ≤ ENNReal.ofReal (2 * lpNorm f ∞ μ) ∧
      solvesDirichlet ν k r 0 (killedSkewResolventLinear hQ ν.2 hlam hk f) := by
  intro μ
  let u := killedSkewResolventLinear hQ ν.2 hlam hk f
  let r := f - lam • toL2 u
  have hw := (killedSkewResolventLinear_weak_iff hQ ν.2 hlam hk hs f u).mpr rfl
  have hl : ∀ᵐ x ∂μ, ‖(lam • toL2 u) x‖ ≤ lpNorm f ∞ μ := by
    rcases hlam.eq_or_lt with h | h
    · rw [← h, zero_smul]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx, Pi.zero_apply, norm_zero]
      exact lpNorm_nonneg
    obtain ⟨hm, hb⟩ := killedSkewResolventL2_linf hQ ν.2 h hk f hf
    change lpNorm (toL2 u) ∞ μ ≤ lam⁻¹ * lpNorm f ∞ μ at hb
    change MemLp (toL2 u) ∞ μ at hm
    filter_upwards [Lp.coeFn_smul lam (toL2 u), ae_le_lpNorm_exponent_top hm] with x hx hx'
    rw [hx, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos h]
    exact (mul_le_mul_of_nonneg_left (hx'.trans hb) h.le).trans_eq
      (mul_inv_cancel_left₀ h.ne' _)
  have hr : ∀ᵐ x ∂μ, ‖r x‖ ≤ 2 * lpNorm f ∞ μ := by
    filter_upwards [Lp.coeFn_sub f (lam • toL2 u), ae_le_lpNorm_exponent_top hf, hl]
      with x hx hx' hy
    rw [show r x = _ from hx, Pi.sub_apply, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hx' hy)
  have hm := memLp_top_of_bound (Lp.memLp r).aestronglyMeasurable _ hr
  refine ⟨r, hm, ?_, ?_⟩
  · rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hr
  · intro v
    unfold r
    rw [inner_sub_left, real_inner_smul_left, inner_zero_left, sub_zero]
    exact eq_sub_of_add_eq' (hw v)

private theorem uniformReps [NeZero d] (osc : oscillationStmt) (hd : 2 ≤ d)
    {z : Vec d} {L : ℝ} (hL : 0 < L)
    (hk : MemLp k ∞ (volume.restrict (openCube z L)))
    (hs : ∀ᵐ x ∂volume.restrict (openCube z L), matTranspose (k x) = -k x)
    (hlam : 0 ≤ lam) (f : ScalarL2 (openCube z L))
    (hf : MemLp f ∞ (volume.restrict (openCube z L))) {a : ℝ} (ha : 0 < a) :
    let Q := openCube z L
    let μ := volume.restrict Q
    ∃ α M : ℝ, 0 < α ∧ 0 ≤ M ∧ ∀ ν : Ioi (0 : ℝ), a ≤ ν.1 →
      ∃ v : C(closure Q, ℝ), (∀ x : closure Q, x.1 ∉ Q → v x = 0) ∧
        killedSkewResolventL2 (killed_openCube_domain z L) ν.2 hlam hk f =ᵐ[μ]
          pairingClosedMapExtension v ∧
        pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension v) ≤
          ENNReal.ofReal M := by
  intro Q μ
  obtain ⟨α, C, hα, hC, hest⟩ := holderEstimate osc hd a (lpNorm k ∞ μ) L ha hL
  have hf0 : 0 ≤ lpNorm f ∞ μ := lpNorm_nonneg
  refine ⟨α, C * (2 * lpNorm f ∞ μ), hα.1, by positivity, ?_⟩
  intro ν hν
  obtain ⟨r, hr, hb, hw⟩ := residual (killed_openCube_domain z L) hk hs hlam f hf ν
  have h0 : ⇑(0 : HilbertVectorL2 Q) =ᵐ[μ] 0 := Lp.coeFn_zero _ _ _
  have hm : MemLp (0 : HilbertVectorL2 Q) ∞ μ := (memLp_congr_ae h0).mpr MemLp.zero
  have hc : ∃ c : Mat d, matTranspose c = -c ∧ ∀ᵐ x ∂μ, ‖k x - c‖ ≤ lpNorm k ∞ μ := by
    refine ⟨0, by rw [neg_zero]; exact Matrix.transpose_zero, ?_⟩
    simpa only [sub_zero] using ae_le_lpNorm_exponent_top hk
  obtain ⟨v, hz, he, hv⟩ := hest z ν hν k hk hs hc r 0 hr hm _ hw
  refine ⟨v, hz, he, (le_add_left le_rfl).trans (hv.trans ?_)⟩
  rw [eLpNorm_congr_ae h0, eLpNorm_zero, add_zero, ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_right hb _

private theorem pointwiseBound {α M : ℝ} (hM : 0 ≤ M) (g : Vec d → ℝ)
    (hv : pairingHolderSeminormOn Q α g ≤ ENNReal.ofReal M)
    {x y : Vec d} (hx : x ∈ Q) (hy : y ∈ Q) :
    |g y - g x| ≤ M * euclideanDist y x ^ α := by
  by_cases hxy : y = x
  · rw [hxy, sub_self, abs_zero]
    exact mul_nonneg hM (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
  have hd : 0 < euclideanDist y x :=
    lt_of_le_of_ne (euclideanDist_nonneg y x) (Ne.symm (mt euclideanDist_eq_zero_iff.mp hxy))
  have ht : ENNReal.ofReal (‖g y - g x‖ / euclideanDist y x ^ α) ≤
      pairingHolderSeminormOn Q α g :=
    le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le x
      (le_iSup_of_le hx (le_iSup_of_le hxy le_rfl))))
  rw [← Real.norm_eq_abs]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hd α)).mp
    ((ENNReal.ofReal_le_ofReal_iff hM).mp (ht.trans hv))

private theorem holderRadius {α M ε : ℝ} (hα : 0 < α) (hM : 0 ≤ M) (hε : 0 < ε)
    (x : closure Q) :
    ∃ r > (0 : ℝ), ∀ v : C(closure Q, ℝ),
      pairingHolderSeminormOn (closure Q) α (pairingClosedMapExtension v) ≤ ENNReal.ofReal M →
      ∀ y : closure Q, dist (y : Vec d) x < r → |v y - v x| < ε := by
  have hc : Continuous (fun y : Vec d => euclideanDist y x) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact ((HilbertVec.continuousLinearEquivVec d).symm.continuous.sub continuous_const).norm
  have he : ∀ᶠ y : Vec d in 𝓝 (x : Vec d), M * euclideanDist y x ^ α < ε :=
    ((Real.continuous_rpow_const hα.le).comp hc |>.const_mul M).continuousAt
      (x := (x : Vec d)) |>.eventually (gt_mem_nhds (by simpa [Real.zero_rpow hα.ne']))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro v hv y hy
  have hb := pointwiseBound hM (pairingClosedMapExtension v) hv x.2 y.2
  have hg (z : closure Q) : pairingClosedMapExtension v z.1 = v z := dite_eq_left z.2
  rw [hg, hg] at hb
  exact hb.trans_lt (h (y := y.1) hy)

/-- Lemma 3.6 for the discounted resolvent. Uniqueness identifies the
continuous versions obtained with different local viscosity thresholds. -/
theorem jointContinuity [NeZero d] (osc : oscillationStmt) (hd : 2 ≤ d)
    (z : Vec d) (L : ℝ) (hL : 0 < L) :
    let Q := openCube z L
    let μ := volume.restrict Q
    ∀ (k : CoeffField d) (hk : MemLp k ∞ μ), (∀ᵐ x ∂μ, matTranspose (k x) = -k x) →
    ∀ (lam : ℝ) (hlam : 0 ≤ lam) (f : ScalarL2 Q), MemLp f ∞ μ →
      ∃ v : Ioi (0 : ℝ) → C(closure Q, ℝ),
        (∀ ν, ∀ x : closure Q, x.1 ∉ Q → v ν x = 0) ∧
        (∀ ν : Ioi (0 : ℝ),
          killedSkewResolventL2 (killed_openCube_domain z L) ν.2 hlam hk f =ᵐ[μ]
            pairingClosedMapExtension (v ν)) ∧
        Continuous (fun p : Ioi (0 : ℝ) × closure Q => v p.1 p.2) := by
  intro Q μ k hk hs lam hlam f hf
  let hQ := killed_openCube_domain z L
  let F (ν : Ioi (0 : ℝ)) := killedSkewResolventL2 hQ ν.2 hlam hk f
  have hc : Continuous F := toL2.continuous.comp (continuousClass hQ hk hs hlam f)
  have ex (ν : Ioi (0 : ℝ)) : ∃ v : C(closure Q, ℝ),
      (∀ x : closure Q, x.1 ∉ Q → v x = 0) ∧ F ν =ᵐ[μ] pairingClosedMapExtension v := by
    obtain ⟨_, _, _, _, h⟩ := uniformReps osc hd hL hk hs hlam f hf ν.2
    obtain ⟨v, hz, he, _⟩ := h ν le_rfl
    exact ⟨v, hz, he⟩
  choose v hz he using ex
  refine ⟨v, hz, he, continuous_iff_continuousAt.mpr ?_⟩
  rintro ⟨ν, x⟩
  have hae (p : Ioi (0 : ℝ)) : ∀ᵐ y ∂μ, ∀ hy : y ∈ closure Q, F p y = v p ⟨y, hy⟩ := by
    filter_upwards [he p] with y hy hy'
    exact hy.trans (dite_eq_left hy')
  apply killed_continuousAt_rep_eval hQ hae ν x hc.continuousAt
  intro ε hε
  obtain ⟨α, M, hα, hM, h⟩ := uniformReps osc hd hL hk hs hlam f hf (half_pos ν.2)
  obtain ⟨r, hr, hr'⟩ := holderRadius hα hM hε x
  refine ⟨r, hr, ?_⟩
  have hν : ∀ᶠ p : Ioi (0 : ℝ) in 𝓝 ν, ν.1 / 2 < p.1 :=
    continuous_subtype_val.continuousAt.eventually (eventually_gt_nhds (half_lt_self ν.2))
  filter_upwards [hν] with p hp
  obtain ⟨w, hw, hw', hw''⟩ := h p hp.le
  have hv : v p = w := by
    apply killed_rep_ext hQ.isOpen (fun y hy => (hz p y hy).trans (hw y hy).symm)
    filter_upwards [hae p, hw'] with y hy hy' hyQ
    exact (hy hyQ).symm.trans (hy'.trans (dite_eq_left hyQ))
  rw [hv]
  exact hr' w hw''

end SpontaneousStochasticity.UniformRates.Continuity
