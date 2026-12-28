module

public import SpontaneousStochasticity.Pairing.RandomScore
import SpontaneousStochasticity.Pairing.Characterization
import SpontaneousStochasticity.Pairing.Law
public import SpontaneousStochasticity.ABKHomogenization.UpperShells
import Algsuperdiff.Section5.Support.FieldSolutionMap
import Homogenization.Sobolev.H1.Algebra.H1Function
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Basic.ENNReal.Inv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Scalar normalization for the local pairing at a fixed spatial scale -/

public section

namespace SpontaneousStochasticity.PairingScaling

open Pairing Homogenization Algsuperdiff.Section4.Support MeasureTheory Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology

variable {d : ℕ} {U Q : Set (Vec d)}

/-- The sum of the uniform test norm and the scale-weighted Euclidean gradient norm. -/
@[expose] noncomputable def pairingTestSize (r : ℤ) (φ : Vec d → ℝ) : ℝ≥0∞ :=
  (⨆ x : Vec d, ENNReal.ofReal |φ x|) +
    ENNReal.ofReal ((3 : ℝ) ^ r) *
      (⨆ x : Vec d, ENNReal.ofReal (euclideanNorm (fun i => fderiv ℝ φ x (basisVec i))))

private theorem pairingHolderSeminormOn_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (f : Vec d → E) :
    pairingHolderSeminormOn U α (c • f) =
      ENNReal.ofReal c * pairingHolderSeminormOn U α f := by
  unfold pairingHolderSeminormOn
  simp only [ENNReal.mul_iSup, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc, mul_div_assoc, ENNReal.ofReal_mul hc]

private theorem holderPairNorm_smul (r : ℤ) (β s : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (u : H1Function U) (F : Vec d → Vec d) :
    holderPairNorm r β s U (c • u).toFun (c • F) =
      ENNReal.ofReal c * holderPairNorm r β s U u.toFun F := by
  have hF : HilbertVec.ofVec ∘ (c • F) = c • (HilbertVec.ofVec ∘ F) := by
    funext x
    exact map_smul (HilbertVec.ofVecL d) c (F x)
  rw [holderPairNorm, holderPairNorm, H1Function.smul_toFun, hF]
  change _ * pairingHolderSeminormOn U _ (c • u.toFun) + _ = _
  rw [pairingHolderSeminormOn_smul _ hc, pairingHolderSeminormOn_smul _ hc, mul_add]
  ac_rfl

private theorem pairingTestSize_smul (r : ℤ) {c : ℝ} (hc : 0 ≤ c) (φ : Vec d → ℝ)
    (hφ : ContDiff ℝ 1 φ) :
    pairingTestSize r (c • φ) = ENNReal.ofReal c * pairingTestSize r φ := by
  have hd (x : Vec d) : (fun i => fderiv ℝ (c • φ) x (basisVec i)) =
      c • (fun i => fderiv ℝ φ x (basisVec i)) := by
    rw [fderiv_const_smul (hφ.differentiable (by simp)).differentiableAt]
    rfl
  unfold pairingTestSize
  simp only [hd, euclideanNorm_smul, abs_of_nonneg hc, Pi.smul_apply, smul_eq_mul, abs_mul,
    ENNReal.ofReal_mul hc, ← ENNReal.mul_iSup, mul_add]
  ac_rfl

private theorem pairing_inv_mul_le_one {a : ℝ} (ha : 0 < a) {N : ℝ≥0∞}
    (hN : N ≤ ENNReal.ofReal a) : ENNReal.ofReal a⁻¹ * N ≤ 1 := by
  rw [ENNReal.ofReal_inv_of_pos ha]
  exact (mul_le_mul_right hN _).trans_eq
    (ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top)

/-- Normalize a test with a positive upper bound for its scaled size. -/
private theorem isLocalPairingTest_inv_smul {r : ℤ} {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (hQ : tsupport φ ⊆ Q)
    {a : ℝ} (ha : 0 < a) (h : pairingTestSize r φ ≤ ENNReal.ofReal a) :
    IsLocalPairingTest r Q (a⁻¹ • φ) := by
  refine ⟨hφ.const_smul a⁻¹, HasCompactSupport.smul_left hcφ,
    (tsupport_smul_subset_right (fun _ : Vec d => a⁻¹) φ).trans hQ, ?_⟩
  change pairingTestSize r (a⁻¹ • φ) ≤ 1
  rw [pairingTestSize_smul r (inv_nonneg.mpr ha.le) φ hφ]
  exact pairing_inv_mul_le_one ha h

/-- Normalize a solution and its divergence load by the same scalar. -/
private theorem isLocalPairingSolution_inv_smul {r : ℤ} {β ν s : ℝ} {k : PairingSkewField U}
    {u : H1Function U} {F : Vec d → Vec d} (hu : ContinuousOn u.toFun (closure U))
    (hF : ContinuousOn F (closure U))
    (he : IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + pairingSkewExtension k x) U u F)
    {a : ℝ} (ha : 0 < a) (h : holderPairNorm r β s U u.toFun F ≤ ENNReal.ofReal a) :
    IsLocalPairingSolution r β ν s k (a⁻¹ • u) (a⁻¹ • F) := by
  refine ⟨?_, hF.const_smul a⁻¹, ?_, ?_⟩
  · rw [H1Function.smul_toFun]
    exact hu.const_smul a⁻¹
  · rw [holderPairNorm_smul r β s (inv_nonneg.mpr ha.le) u F]
    exact pairing_inv_mul_le_one ha h
  · intro w
    simp only [H1Function.smul_grad, Pi.smul_apply, matVecMul_smul, vecDot_smul_left,
      integral_const_mul, he w, mul_neg]

private theorem abs_pairing_le_of_positive_bounds {r : ℤ} {β ν s : ℝ} (z : Vec d)
    (k : PairingSkewField (openCube z ((3 : ℝ) ^ (r + 1))))
    (hν : 0 < ν) (hs : 0 < s) (hscore : localPairingScore r β ν s z k ≠ ⊤)
    (u v : H1Function (openCube z ((3 : ℝ) ^ (r + 1)))) (φ : Vec d → ℝ)
    {F G : Vec d → Vec d}
    (hu : ContinuousOn u.toFun (closure (openCube z ((3 : ℝ) ^ (r + 1)))))
    (hv : ContinuousOn v.toFun (closure (openCube z ((3 : ℝ) ^ (r + 1)))))
    (hF : ContinuousOn F (closure (openCube z ((3 : ℝ) ^ (r + 1)))))
    (hG : ContinuousOn G (closure (openCube z ((3 : ℝ) ^ (r + 1)))))
    (he : IsDivFormWeakSolutionOn (fun x => ν • (1 : Mat d) + pairingSkewExtension k x) _ u F)
    (he' : IsDivFormWeakSolutionOn
      (fun x => ν • (1 : Mat d) + pairingSkewExtension (pairingAdjoint k) x) _ v G)
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hQ : tsupport φ ⊆ openCube z ((3 : ℝ) ^ r)) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : pairingTestSize r φ ≤ ENNReal.ofReal a)
    (hB : holderPairNorm r β s (openCube z ((3 : ℝ) ^ (r + 1))) u.toFun F ≤ ENNReal.ofReal b)
    (hC : holderPairNorm r β s (openCube z ((3 : ℝ) ^ (r + 1))) v.toFun G ≤ ENNReal.ofReal c) :
    |ν * (volume (openCube z ((3 : ℝ) ^ r))).toReal⁻¹ *
      ∫ x in openCube z ((3 : ℝ) ^ r), φ x * vecDot (u.grad x) (v.grad x)| ≤
        a * s * b * c * (localPairingScore r β ν s z k).toReal := by
  let Q := openCube z ((3 : ℝ) ^ r)
  let t : {f // IsLocalPairingTest r Q f} :=
    ⟨a⁻¹ • φ, isLocalPairingTest_inv_smul hφ hcφ hQ ha hA⟩
  let f : LocalPairingSolution r β ν s k :=
    ⟨⟨b⁻¹ • u, b⁻¹ • F⟩, isLocalPairingSolution_inv_smul hu hF he hb hB⟩
  let g : LocalPairingSolution r β ν s (pairingAdjoint k) :=
    ⟨⟨c⁻¹ • v, c⁻¹ • G⟩, isLocalPairingSolution_inv_smul hv hG he' hc hC⟩
  have h : ENNReal.ofReal ((ν / s) * |(volume Q).toReal⁻¹ *
      ∫ x in Q, t.1 x * vecDot (f.1.1.grad x) (g.1.1.grad x)|) ≤
        localPairingScore r β ν s z k := by
    rw [localPairingScore_eq_iSup_ambient]
    exact le_iSup_of_le t (le_iSup_of_le f (le_iSup_of_le g le_rfl))
  have h' := ENNReal.toReal_mono hscore h
  rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hν.le hs.le) (abs_nonneg _))] at h'
  let I := ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)
  have hi : (∫ x in Q, t.1 x * vecDot (f.1.1.grad x) (g.1.1.grad x)) =
      (a⁻¹ * b⁻¹ * c⁻¹) * I := by
    rw [← integral_const_mul]
    congr 1
    funext x
    change (a⁻¹ * φ x) * vecDot ((b⁻¹ • u).grad x) ((c⁻¹ • v).grad x) = _
    rw [H1Function.smul_grad, H1Function.smul_grad, vecDot_smul_left, vecDot_smul_right]
    ring
  rw [hi, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
    abs_of_nonneg (by positivity : 0 ≤ a⁻¹ * b⁻¹ * c⁻¹)] at h'
  change |ν * (volume Q).toReal⁻¹ * I| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg hν.le,
    abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  calc
    _ = (a * s * b * c) * ((ν / s) *
        ((volume Q).toReal⁻¹ * ((a⁻¹ * b⁻¹ * c⁻¹) * |I|))) := by
          field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left h' (by positivity)

private theorem pairingTestSize_lt_top (r : ℤ) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    pairingTestSize r φ < ⊤ := by
  obtain ⟨A, hA⟩ := hφ.continuous.bounded_above_of_compact_support hcφ
  obtain ⟨B, hB⟩ :=
    (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hcφ.fderiv (𝕜 := ℝ))
  have hgrad (x : Vec d) : euclideanNorm (fun i => fderiv ℝ φ x (basisVec i)) ≤
      (d : ℝ) * max B 0 := by
    rw [euclideanNorm_eq_norm_ofVec]
    refine (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (pi_norm_le_iff_of_nonneg (le_max_right B 0)).2 fun i => ?_
    calc
      _ ≤ ‖fderiv ℝ φ x‖ * ‖basisVec i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max B 0 * 1 := mul_le_mul ((hB x).trans (le_max_left _ _)) (by simp [basisVec, Pi.norm_single])
        (norm_nonneg _) (le_max_right _ _)
      _ = _ := mul_one _
  unfold pairingTestSize
  refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
  · exact (iSup_le fun x => ENNReal.ofReal_le_ofReal (Real.norm_eq_abs (φ x) ▸ hA x)).trans_lt
      ENNReal.ofReal_lt_top
  · exact (iSup_le fun x => ENNReal.ofReal_le_ofReal (hgrad x)).trans_lt ENNReal.ofReal_lt_top

/-- The scale-`r` test of an unnormalized forward and adjoint solution is
bounded by the two Hölder sizes and the actual local score (equation (5.3)). -/
theorem abs_cutoff_pairing_le {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (ν : {v : ℝ // 0 < v})
    (r : ℤ) (z : Vec d) (j : OmegaReg d gamma) :
    let U := openCube z ((3 : ℝ) ^ (r + 1))
    let Q := openCube z ((3 : ℝ) ^ r)
    let β := Creg * Real.sqrt gamma
    let s := (effectiveDiffusivity P hP r ν).1
    let hg : 0 < gamma := by obtain ⟨hp, _, _, _, _, _⟩ := hP; exact hp.gamma_pos
    let κ := Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j)
    ∀ (u v : H1Function U) (F G : Vec d → Vec d) (φ : Vec d → ℝ),
      ContinuousOn u.toFun (closure U) → ContinuousOn v.toFun (closure U) →
      ContinuousOn F (closure U) → ContinuousOn G (closure U) →
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + κ x) U u F →
      IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + -κ x) U v G →
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      holderPairNorm r β s U u.toFun F < ⊤ →
      holderPairNorm r β s U v.toFun G < ⊤ →
      |ν.1 * (volume Q).toReal⁻¹ * ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)| ≤
        (pairingTestSize r φ).toReal * s * (holderPairNorm r β s U u.toFun F).toReal *
        (holderPairNorm r β s U v.toFun G).toReal *
        (localPairingRandomScore hP Creg r ν z j.1).toReal := by
  intro U Q β s hg κ u v F G φ hu hv hF hG he he' hφ hcφ hQ hB hC
  have hA := pairingTestSize_lt_top r hφ hcφ
  let k := pairingLocalCutoffField r z j.1
  have hm : MeasurableSet U := MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Ioo
  have hcut (b : Bool) (x : Vec d) (hx : x ∈ U) :
      pairingSkewExtension (if b then pairingAdjoint k else k) x =
        if b then -κ x else κ x := by
    rw [pairingSkewExtension, dite_eq_left (subset_closure hx)]
    have hk := pairingLocalCutoffField_apply_omegaReg hg r z j ⟨x, subset_closure hx⟩
    cases b <;> simpa [k, κ, pairingAdjoint] using hk
  have hweak (b : Bool) (w : H1Function U) (H : Vec d → Vec d)
      (hw : IsDivFormWeakSolutionOn
        (fun x => ν.1 • (1 : Mat d) + if b then -κ x else κ x) U w H) :
      IsDivFormWeakSolutionOn
        (fun x => ν.1 • (1 : Mat d) + pairingSkewExtension (if b then pairingAdjoint k else k) x)
        U w H := by
    exact Algsuperdiff.Section5.Support.isDivFormWeakSolutionOn_congr_coeff hm
      (fun x hx => congrArg (fun M => ν.1 • (1 : Mat d) + M) (hcut b x hx).symm) hw
  let A := (pairingTestSize r φ).toReal
  let B := (holderPairNorm r β s U u.toFun F).toReal
  let C := (holderPairNorm r β s U v.toFun G).toReal
  let R := (localPairingRandomScore hP Creg r ν z j.1).toReal
  have hs : 0 < s := (effectiveDiffusivity P hP r ν).2
  have hfin : localPairingScore r β ν s z k ≠ ⊤ :=
    (localPairingRandomScore_lt_top hP Creg hβ₀ hβ r ν z j.1).ne
  have hlim : Tendsto (fun ε : ℝ => (A + ε) * s * (B + ε) * (C + ε) * R)
      (𝓝[>] 0) (𝓝 (A * s * B * C * R)) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      nhdsWithin_le_nhds
    simpa only [add_zero] using
      ((((tendsto_const_nhds (x := A)).add hε).mul (tendsto_const_nhds (x := s))).mul
        ((tendsto_const_nhds (x := B)).add hε) |>.mul
        ((tendsto_const_nhds (x := C)).add hε)).mul (tendsto_const_nhds (x := R))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  have hp : 0 < ε := hε
  have bound {N : ℝ≥0∞} (hN : N < ⊤) : N ≤ ENNReal.ofReal (N.toReal + ε) := by
    exact (ENNReal.ofReal_toReal hN.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hp.le))
  exact abs_pairing_le_of_positive_bounds z k ν.2 hs hfin u v φ hu hv hF hG
    (hweak false u F he) (hweak true v G he') hφ hcφ hQ
    (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hp)
    (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hp)
    (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hp) (bound hA) (bound hB) (bound hC)

private theorem pairing_weakSolution_smul_coefficient {a : Vec d → Mat d} {u : H1Function U}
    {F : Vec d → Vec d} (c : ℝ) (h : IsDivFormWeakSolutionOn a U u F) :
    IsDivFormWeakSolutionOn (c • a) U u (c • F) := by
  intro w
  simp only [Pi.smul_apply, smul_matVecMul, vecDot_smul_left, integral_const_mul, h w, mul_neg]

private theorem holderPairNorm_smul_load (r : ℤ) (β : ℝ) {s : ℝ} (hs : 0 < s)
    (u : Vec d → ℝ) (F : Vec d → Vec d) :
    holderPairNorm r β s U u (s • F) = holderPairNorm r β 1 U u F := by
  have hF : HilbertVec.ofVec ∘ (s • F) = s • (HilbertVec.ofVec ∘ F) := by
    funext x
    exact map_smul (HilbertVec.ofVecL d) s (F x)
  simp only [holderPairNorm, hF, pairingHolderSeminormOn_smul _ hs.le, inv_one, one_mul]
  congr 1
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- After division of both signed coefficients and loads by effective
diffusivity, the pairing uses `ν / s` and the load term in each pair norm
has unit coefficient before its spatial weight. -/
theorem abs_normalized_cutoff_pairing_le {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (ν : {v : ℝ // 0 < v})
    (r : ℤ) (z : Vec d) (j : OmegaReg d gamma) :
    let U := openCube z ((3 : ℝ) ^ (r + 1))
    let Q := openCube z ((3 : ℝ) ^ r)
    let β := Creg * Real.sqrt gamma
    let s := (effectiveDiffusivity P hP r ν).1
    let hg : 0 < gamma := by obtain ⟨hp, _, _, _, _, _⟩ := hP; exact hp.gamma_pos
    let κ := Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg j)
    ∀ (u v : H1Function U) (F G : Vec d → Vec d) (φ : Vec d → ℝ),
      ContinuousOn u.toFun (closure U) → ContinuousOn v.toFun (closure U) →
      ContinuousOn F (closure U) → ContinuousOn G (closure U) →
      IsDivFormWeakSolutionOn (fun x => s⁻¹ • (ν.1 • (1 : Mat d) + κ x)) U u F →
      IsDivFormWeakSolutionOn (fun x => s⁻¹ • (ν.1 • (1 : Mat d) + -κ x)) U v G →
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
      holderPairNorm r β 1 U u.toFun F < ⊤ → holderPairNorm r β 1 U v.toFun G < ⊤ →
      |(ν.1 / s) * (volume Q).toReal⁻¹ * ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)| ≤
        (pairingTestSize r φ).toReal * (holderPairNorm r β 1 U u.toFun F).toReal *
        (holderPairNorm r β 1 U v.toFun G).toReal *
        (localPairingRandomScore hP Creg r ν z j.1).toReal := by
  intro U Q β s hg κ u v F G φ hu hv hF hG he he' hφ hcφ hQ hB hC
  have hs : 0 < s := (effectiveDiffusivity P hP r ν).2
  have restore {a : Vec d → Mat d} {w : H1Function U} {H : Vec d → Vec d}
      (h : IsDivFormWeakSolutionOn (s⁻¹ • a) U w H) :
      IsDivFormWeakSolutionOn a U w (s • H) := by
    simpa only [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] using
      pairing_weakSolution_smul_coefficient s h
  have hnormF := holderPairNorm_smul_load (U := U) r β hs u.toFun F
  have hnormG := holderPairNorm_smul_load (U := U) r β hs v.toFun G
  have h := abs_cutoff_pairing_le hP Creg hβ₀ hβ ν r z j u v (s • F) (s • G) φ hu hv
    (hF.const_smul s) (hG.const_smul s) (restore he) (restore he') hφ hcφ hQ
    (hnormF.symm ▸ hB) (hnormG.symm ▸ hC)
  change |ν.1 * (volume Q).toReal⁻¹ * ∫ x in Q, φ x * vecDot (u.grad x) (v.grad x)| ≤
    (pairingTestSize r φ).toReal * s * (holderPairNorm r β s U u.toFun (s • F)).toReal *
    (holderPairNorm r β s U v.toFun (s • G)).toReal *
    (localPairingRandomScore hP Creg r ν z j.1).toReal at h
  rw [hnormF, hnormG] at h
  refine le_of_mul_le_mul_right ?_ hs
  convert h using 1
  · rw [← abs_of_pos hs, ← abs_mul]
    congr 1
    rw [abs_of_pos hs]
    field_simp
  · ring

/-- Read the local field in the anchored gauge, retaining the constant that
restores the stationary cutoff. -/
theorem pairingLocalCutoffField_eq_anchoredStream_sub_upper {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (r : ℤ) (z : Vec d) (x : closure (openCube z ((3 : ℝ) ^ (r + 1)))) :
    let κ := Cutoff.cutoff r (Gauge.cutoffSampleOfOmegaReg hg.1 j)
    (pairingLocalCutoffField r z j.1).1 x =
      anchoredStream hg j x.1 - ABKHomogenization.upperShellField j r z x.1 -
        (anchoredStream hg j z - κ z) := by
  intro κ
  rw [pairingLocalCutoffField_apply_omegaReg hg.1 r z j x]
  have h := (ABKHomogenization.anchoredStream_sub_cutoff_sub_upperShellField hg j r z).2 x.1
  change anchoredStream hg j x.1 =
    κ x.1 + ABKHomogenization.upperShellField j r z x.1 + (anchoredStream hg j z - κ z) at h
  rw [h]
  abel

/-- The expected absolute pairing uses the fourth moment of the score and
the `4/3` moment of the product of the pair sizes, with the test size absorbed
in that product. Multipliers and observables may depend on the same shells. -/
theorem lintegral_cutoff_pairing_le {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt gamma)
    (hβ : Creg * Real.sqrt gamma < 1 / 2) (r : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d)
    {Y M : ShellSequence d → ℝ≥0∞}
    (hM : AEMeasurable M P.toMeasure)
    (h : ∀ᵐ j ∂P.toMeasure, Y j ≤
      localPairingRandomScore hP Creg r ν z j * M j) :
    (∫⁻ j, Y j ∂P.toMeasure) ≤ localPairingFourthMoment hP Creg r ν *
      (∫⁻ j, M j ^ (4 / 3 : ℝ) ∂P.toMeasure) ^ (3 / 4 : ℝ) := by
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hm : Measurable (localPairingRandomScore hP Creg r ν z) :=
    (measurable_localPairingRandomScore hP Creg hβ₀ hβ r ν z).mono
      (Shell.restrictionSigma_le_ambient (Iic r) _) le_rfl
  refine (lintegral_mono_ae h).trans ?_
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq P.toMeasure hpq hm.aemeasurable hM
  rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num] at hH
  have hpow (x : ℝ≥0∞) : x ^ (4 : ℝ) = x ^ (4 : ℕ) :=
    ENNReal.rpow_natCast x 4
  simp_rw [hpow] at hH
  rw [localPairingRandomScore_fourthMoment_eq hP Creg r ν z] at hH
  exact hH

/-- A deterministic bound on the pair-size multiplier on an event gives a
fourth-root bound for the pairing restricted to that event. -/
theorem lintegral_cutoff_pairing_fourth_on_event_le {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (Creg : ℝ) (r : ℤ) (ν : {v : ℝ // 0 < v}) (z : Vec d)
    (E : Set (ShellSequence d)) (Y : ShellSequence d → ℝ≥0∞) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ᵐ j ∂P.toMeasure, j ∈ E → Y j ≤ localPairingRandomScore hP Creg r ν z j * K) :
    (∫⁻ j, (E.indicator Y j) ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ) ≤
      localPairingFourthMoment hP Creg r ν * K := by
  classical
  let R := localPairingRandomScore hP Creg r ν z
  have hp : ∀ᵐ j ∂P.toMeasure, (E.indicator Y j) ^ (4 : ℕ) ≤ R j ^ (4 : ℕ) * K ^ (4 : ℕ) := by
    filter_upwards [h] with j hj
    by_cases hjE : j ∈ E
    · rw [indicator_of_mem hjE, ← mul_pow]
      exact pow_le_pow_left' (hj hjE) 4
    · rw [indicator_of_notMem hjE, zero_pow (by decide : (4 : ℕ) ≠ 0)]
      exact zero_le
  calc
    _ ≤ (∫⁻ j, R j ^ (4 : ℕ) * K ^ (4 : ℕ) ∂P.toMeasure) ^ (1 / 4 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae hp) (by norm_num)
    _ = _ := by
      rw [lintegral_mul_const' (K ^ (4 : ℕ)) _ (ENNReal.pow_ne_top hK),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 4 : ℝ)),
        localPairingRandomScore_fourthMoment_eq hP Creg r ν z,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

end SpontaneousStochasticity.PairingScaling
