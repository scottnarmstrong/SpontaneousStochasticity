module

import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
public import SpontaneousStochasticity.Pairing.Basic
public import SpontaneousStochasticity.Newton.NewtonianField
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Stream
public import SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
import all SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import SpontaneousStochasticity.Bilinear.LocalEnergy
public import SpontaneousStochasticity.Holdercut.Finite
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Classical.CubeGeometry

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Clipped resolvent data and the Newtonian divergence load -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open SpontaneousStochasticity.Newton DivergenceFormProcess.Form.ZeroTraceSobolev
open Bilinear Holdercut Perturb
open Algsuperdiff.Section4.Support DivergenceFormProcess.Form
open Homogenization Homogenization.Book.Ch02 MeasureTheory Pairing Resolvent Set WithLp
open scoped ENNReal Matrix.Norms.Elementwise

/-- Lemma 3.4 for a bounded skew coefficient. -/
@[expose] def killedSkewResolventL2_linfStmt : Prop :=
  ∀ {d : ℕ} {Q : Set (Vec d)} {k : CoeffField d} {nu lam : ℝ}
    [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 < lam) (hk : MemLp k ∞ (volume.restrict Q))
    (f : ScalarL2 Q) (_hf : MemLp f ∞ (volume.restrict Q)),
    let u := killedSkewResolventL2 hQ hnu hlam.le hk f
    MemLp u ∞ (volume.restrict Q) ∧ (eLpNorm u ∞ (volume.restrict Q)).toReal ≤
      lam⁻¹ * (eLpNorm f ∞ (volume.restrict Q)).toReal

/-- Lemma 3.4 for a bounded skew coefficient. -/
@[expose] def killedSkewResolventL2_energyStmt : Prop :=
  ∀ {d : ℕ} {Q : Set (Vec d)} {k : CoeffField d} {nu lam : ℝ}
    [NeZero d] (hQ : IsOpenBoundedConvexDomain Q)
    (hnu : 0 < nu) (hlam : 0 < lam) (hk : MemLp k ∞ (volume.restrict Q)) (f : ScalarL2 Q),
    ‖killedSkewResolventL2 hQ hnu hlam.le hk f‖ ≤ lam⁻¹ * ‖f‖ ∧
      nu * ‖gradient (killedSkewResolventLinear hQ hnu hlam.le hk f)‖ ^ 2 ≤
        (4 * lam)⁻¹ * ‖f‖ ^ 2

/-- The divergence lift of Lemma 3.7. -/
@[expose] def newtonian_fieldStmt : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d),
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (M : ℤ) (b : Vec d → ℝ),
      let a := (3 : ℝ) ^ M
      let Q := openCube z a
      let F := Newton.newtonField z a b
      let μ := volume.restrict Q
      MemLp b ∞ μ →
      (∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x in Q, fderiv ℝ φ x (ofLp (F x))) = -(∫ x in Q, b x * φ x)) ∧
      MemLp F ∞ μ ∧
      lpNorm F ∞ μ ≤ C * a * lpNorm b ∞ μ ∧
      ∀ s : ℝ, 0 < s → s < 1 → ∀ x ∈ closure Q, ∀ x' ∈ closure Q,
        (3 : ℝ) ^ (s * (M : ℝ)) * ‖F x - F x'‖ ≤
          (C / (1 - s)) * a * lpNorm b ∞ μ *
            ‖(toLp 2 (x - x') : EuclideanSpace ℝ (Fin d))‖ ^ s

private theorem bounded_load_norm_sq {d : ℕ} (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : ScalarL2 (openCube z r))
    (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    ‖f‖ ^ 2 ≤ (volume (openCube z r)).toReal *
      (eLpNorm f ∞ (volume.restrict (openCube z r))).toReal ^ 2 := by
  let Q := openCube z r
  let π := volume.restrict Q
  let A := eLpNorm f ∞ π
  have hπ : π univ ≠ ⊤ := by
    rw [show π univ = volume Q from Measure.restrict_apply_univ Q, Classical.volume_openCube_side z hr]
    exact ENNReal.ofReal_ne_top
  have hA : A ≠ ⊤ := hf.eLpNorm_ne_top
  have hb : eLpNorm f 2 π ≤ A * (π univ) ^ (1 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_top, inv_zero, sub_zero, one_div] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ∞) le_top
        hf.aestronglyMeasurable)
  have hc := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hA (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hπ)) hb
  dsimp only [π] at hc
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
    Measure.restrict_apply_univ, ← Lp.norm_def] at hc
  calc
    ‖f‖ ^ 2 ≤ (A.toReal * Real.sqrt (volume Q).toReal) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]

variable {d : ℕ}

private theorem newton_test_eq (φ : Vec d → ℝ) (x v : Vec d) :
    vecDot v (euclideanGradient φ x) = fderiv ℝ φ x v := by
  have hv : (∑ i : Fin d, v i • basisVec i) = v := by
    ext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    _ = ∑ i : Fin d, v i • fderiv ℝ φ x (basisVec i) := rfl
    _ = fderiv ℝ φ x (∑ i : Fin d, v i • basisVec i) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := congrArg (fderiv ℝ φ x) hv

private theorem newton_h10_test {Q : Set (Vec d)} [IsFiniteMeasure (volume.restrict Q)]
    {F : Vec d → EuclideanSpace ℝ (Fin d)} {b : Vec d → ℝ}
    (hF : MemLp F ∞ (volume.restrict Q)) (hb : MemLp b ∞ (volume.restrict Q))
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        (∫ x in Q, fderiv ℝ φ x (ofLp (F x))) = -(∫ x in Q, b x * φ x))
    (φ : H10Function Q) :
    (∫ x in Q, vecDot (ofLp (F x)) (φ.toH1Function.grad x)) =
      -(∫ x in Q, b x * φ.toH1Function.toFun x) := by
  have hF2 : MemLp F 2 (volume.restrict Q) := hF.mono_exponent le_top
  have hFentry (i : Fin d) : MemLp (fun x => ofLp (F x) i) 2 (volume.restrict Q) :=
    hF2.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i)
  have hb2 : MemLp (-b) 2 (volume.restrict Q) := (hb.mono_exponent le_top).neg
  have htest := killed_flux_weak_of_smooth hFentry hb2 (by
    intro ψ hs hc hsub
    simp only [newton_test_eq, Pi.neg_apply, neg_mul, integral_neg]
    exact hdiv ψ (hs.of_le (by simp)) hc hsub) φ
  simpa only [Pi.neg_apply, neg_mul, integral_neg] using htest

private theorem seminorm_le_of_scaled_bound {U : Set (Vec d)}
    {F : Vec d → EuclideanSpace ℝ (Fin d)} {s a K : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ U, ∀ y ∈ U, a * ‖F x - F y‖ ≤ K * euclideanDist x y ^ s) :
    pairingHolderSeminormOn U s F ≤ ENNReal.ofReal (K / a) := by
  unfold pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
  have hd : 0 < euclideanDist x y := lt_of_le_of_ne (euclideanDist_nonneg _ _)
    (Ne.symm (euclideanDist_eq_zero_iff.not.mpr hxy))
  have hp := Real.rpow_pos_of_pos hd s
  apply (div_le_div_iff₀ hp ha).2
  rw [mul_comm _ a]
  exact h x hx y hy

/-- Clipping and the Newtonian lift in Proposition 2.5. Apply
this to the negated sample to obtain the adjoint estimate with the same
constant. Both Hölder seminorms are controlled on the closed cube. -/
private theorem sample_load (hl : killedSkewResolventL2_linfStmt) (he : killedSkewResolventL2_energyStmt)
    (hn : newtonian_fieldStmt) (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
        (z : Vec d) (M : ℕ) (ν lam : Ioi (0 : ℝ)) (β : ℝ),
        0 < β → β < 1 →
        let r := (3 : ℝ) ^ M
        let Q := openCube z r
        let μ := volume.restrict Q
        ∀ (f : ScalarL2 Q), MemLp f ∞ μ →
          ∃ (u : H10Function Q) (g : Vec d → Vec d),
            ZeroTraceSobolev.ofH10Function u = killedResolvent hγ j z r ν.property lam.property.le f ∧
            MemLp u.toH1Function.toFun ∞ μ ∧
            lpNorm u.toH1Function.toFun ∞ μ ≤ (lam : ℝ)⁻¹ * lpNorm f ∞ μ ∧
            (ν : ℝ) * ‖u.toH1Function.gradToHilbertVectorL2‖ ^ 2 ≤
              (volume Q).toReal * lpNorm f ∞ μ ^ 2 / (4 * lam : ℝ) ∧
            IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) + anchoredStream hγ j x)
              Q u.toH1Function g ∧
            let S := pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g)
            let T := pairingHolderSeminormOn (closure Q) (1 - β) (HilbertVec.ofVec ∘ g)
            S < ∞ ∧ T < ∞ ∧
              (3 : ℝ) ^ ((M : ℝ) / 2) * S.toReal +
                β * (3 : ℝ) ^ ((1 - β) * (M : ℝ)) * T.toReal ≤ C * r * lpNorm f ∞ μ := by
  obtain ⟨C, hC, hNewton⟩ := hn d hd
  refine ⟨6 * C, by positivity, ?_⟩
  intro γ hγ j z M ν lam β hβ hβ₁ r Q μ f hf
  obtain ⟨u, hu, hw⟩ := killedResolvent_exists_weak_lift hγ j z r ν.property lam.property.le f
  let F := lpNorm f ∞ μ
  let b : Vec d → ℝ := f - (lam : ℝ) • u.toH1Function.toFun
  have hQ := killed_openCube_domain z r
  have hskew : ∀ᵐ x ∂μ, matTranspose (anchoredStream hγ j x) = -anchoredStream hγ j x :=
    Filter.Eventually.of_forall (killed_anchoredStream_skew hγ j)
  have hk : MemLp (anchoredStream hγ j) ∞ μ := by
    have hc := killed_anchoredStream_continuous hγ j
    obtain ⟨B, hB⟩ := hQ.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
      hc.continuousOn
    apply memLp_top_of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with x hx
    exact hB x (subset_closure hx)
  have heq := (killedSkewResolventLinear_weak_iff hQ ν.2 lam.2.le hk hskew f _).mp
    ((killed_weak_lift_iff hQ f u).mpr hw)
  have hae : u.toH1Function.toFun =ᵐ[μ] killedSkewResolventL2 hQ ν.2 lam.2.le hk f := by
    change u.toH1Function.toFun =ᵐ[μ] ⇑(ZeroTraceSobolev.toL2 (killedSkewResolventLinear hQ ν.2 lam.2.le hk f))
    rw [← heq]
    exact u.toH1Function.coeFn_toScalarL2.symm
  obtain ⟨hm, hbnd⟩ := hl hQ ν.2 lam.2 hk f hf
  have hum := hm.ae_eq hae.symm
  have hul := hbnd
  rw [← eLpNorm_congr_ae hae] at hul
  have hb : MemLp b ∞ μ := hf.sub (hum.const_smul (lam : ℝ))
  have hlam : 0 < (lam : ℝ) := lam.property
  have hb' : lpNorm b ∞ μ ≤ 2 * F := by
    calc
      _ ≤ F + lpNorm ((lam : ℝ) • u.toH1Function.toFun) ∞ μ := lpNorm_sub_le hf le_top
      _ = F + (lam : ℝ) * lpNorm u.toH1Function.toFun ∞ μ := by
        rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hlam]
      _ ≤ F + (lam : ℝ) * ((lam : ℝ)⁻¹ * F) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hul hlam.le) F
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, two_mul]
  have hcast : (3 : ℝ) ^ (M : ℤ) = r := zpow_natCast ..
  obtain ⟨hdiv, hLp, -, hH⟩ := hNewton z (M : ℤ) b (by simpa only [hcast] using hb)
  simp only [hcast, Int.cast_natCast] at hdiv hLp hH
  let g (x : Vec d) : Vec d := ofLp (Newton.newtonField z r b x)
  refine ⟨u, g, hu, hum, hul, ?_, ?_, ?_⟩
  · rw [← ZeroTraceSobolev.gradient_ofH10Function, heq]
    apply (he hQ ν.2 lam.2 hk f).2.trans
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (bounded_load_norm_sq z (pow_pos (by norm_num) _) f hf)
      (by positivity)
  · let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
    intro φ
    exact (hw.2 φ).trans (by rw [newton_h10_test hLp hb hdiv φ, neg_neg]; rfl)
  · intro S T
    have hform : HilbertVec.ofVec ∘ g = Newton.newtonField z r b := rfl
    have he (x y : Vec d) : ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ =
        euclideanDist x y := by
      rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    simp only [he] at hH
    have hS : S ≤ ENNReal.ofReal ((C / (1 - (1 / 2 : ℝ))) * r * lpNorm b ∞ μ /
        (3 : ℝ) ^ ((1 / 2 : ℝ) * (M : ℝ))) := by
      unfold S
      rw [hform]
      exact seminorm_le_of_scaled_bound (by positivity) (hH (1 / 2) (by norm_num) (by norm_num))
    have hT : T ≤ ENNReal.ofReal ((C / β) * r * lpNorm b ∞ μ /
        (3 : ℝ) ^ ((1 - β) * (M : ℝ))) := by
      unfold T
      rw [hform]
      have h := hH (1 - β) (sub_pos.mpr hβ₁) (by linarith only [hβ])
      simp only [sub_sub_cancel] at h
      exact seminorm_le_of_scaled_bound (by positivity) h
    refine ⟨hS.trans_lt ENNReal.ofReal_lt_top, hT.trans_lt ENNReal.ofReal_lt_top, ?_⟩
    have hS' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
    have hT' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
    have hr : 0 ≤ r := pow_nonneg (by norm_num) _
    have hb0 : 0 ≤ lpNorm b ∞ μ := lpNorm_nonneg
    rw [ENNReal.toReal_ofReal (by positivity)] at hS'
    rw [ENNReal.toReal_ofReal (by positivity)] at hT'
    have hhalf : (1 / 2 : ℝ) * (M : ℝ) = (M : ℝ) / 2 := by ring
    rw [hhalf] at hS'
    have hs := mul_le_mul_of_nonneg_left hS'
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((M : ℝ) / 2))
    have ht := mul_le_mul_of_nonneg_left hT'
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((1 - β) * (M : ℝ)))
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _).ne'] at hs ht
    have ht' := mul_le_mul_of_nonneg_left ht hβ.le
    have hβC : β * (C / β * r * lpNorm b ∞ μ) = C * r * lpNorm b ∞ μ := by
      field_simp [hβ.ne']
    rw [hβC] at ht'
    have hbt := mul_le_mul_of_nonneg_left hb' (mul_nonneg hC.le hr)
    norm_num at hs
    rw [mul_assoc β]
    linarith only [hs, ht', hbt]

/-- Convert the clipped load and sample energy into the quantities
used by the parent and boundary regularity estimates. -/
theorem scaled_load (hl : killedSkewResolventL2_linfStmt) (he : killedSkewResolventL2_energyStmt)
    (hn : newtonian_fieldStmt) (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
        (M : ℕ) (ν lam : Ioi (0 : ℝ)) (β : ℝ), 0 < β → β < 1 →
        let R := (3 : ℝ) ^ M
        let Q := openCube (0 : Vec d) R
        let μ := volume.restrict Q
        ∀ (f : ScalarL2 Q), MemLp f ∞ μ →
          let F := lpNorm f ∞ μ
          ∃ (u : H10Function Q) (g : Vec d → Vec d),
            ZeroTraceSobolev.ofH10Function u = killedResolvent hγ j 0 R ν.property lam.property.le f ∧
            MemLp u.toH1Function.toFun ∞ μ ∧
            lpNorm u.toH1Function.toFun ∞ μ ≤ (lam : ℝ)⁻¹ * F ∧
            Real.sqrt (ν : ℝ) * normalizedL2On Q (fun x => Real.sqrt (vecNormSq (u.toH1Function.grad x))) ≤
              (Real.sqrt (4 * lam : ℝ))⁻¹ * F ∧
            IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat d) + anchoredStream hγ j x)
              Q u.toH1Function g ∧ ContinuousOn g (closure Q) ∧
            let S := pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g)
            let T := pairingHolderSeminormOn (closure Q) (1 - β) (HilbertVec.ofVec ∘ g)
            S < ∞ ∧ T < ∞ ∧ S.toReal ≤ C * (3 : ℝ) ^ ((M : ℝ) / 2) * F ∧
              T.toReal ≤ (C * R / (β * (3 : ℝ) ^ ((1 - β) * (M : ℝ)))) * F := by
  obtain ⟨C, hC, hload⟩ := sample_load hl he hn d hd
  refine ⟨C, hC, ?_⟩
  intro γ hγ j M ν lam β hβ hβ₁ R Q μ f hf F
  obtain ⟨u, g, hu, hum, hsup, henergy, heq, hS, hT, hsizes⟩ :=
    hload hγ j 0 M ν lam β hβ hβ₁ f hf
  refine ⟨u, g, hu, hum, hsup, ?_, heq, ?_, hS, hT, ?_, ?_⟩
  · have hR : 0 < R := pow_pos (by norm_num) _
    have hV : 0 < (volume Q).toReal := by
      change 0 < (volume (openCube (0 : Vec d) R)).toReal
      rw [Classical.volume_openCube_side _ hR, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
      exact pow_pos hR _
    let b := normalizedL2On Q (fun x => Real.sqrt (vecNormSq (u.toH1Function.grad x)))
    let L := (4 * lam : ℝ)
    have hL : 0 < L := mul_pos (by norm_num) lam.property
    rw [← bilinear_gradient_norm_eq hV] at henergy
    change (ν : ℝ) * (Real.sqrt (volume Q).toReal * b) ^ 2 ≤ _ at henergy
    rw [mul_pow, Real.sq_sqrt hV.le, ← mul_left_comm] at henergy
    have hb : (ν : ℝ) * b ^ 2 ≤ F ^ 2 / L :=
      (le_of_mul_le_mul_left ((show (volume Q).toReal * ((ν : ℝ) * b ^ 2) ≤
        (volume Q).toReal * (F ^ 2 / L) by simpa only [mul_div_assoc] using henergy)) hV)
    have hF : 0 ≤ F := lpNorm_nonneg
    change Real.sqrt (ν : ℝ) * b ≤ (Real.sqrt L)⁻¹ * F
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hF)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt ν.property.le, inv_pow, Real.sq_sqrt hL.le, inv_mul_eq_div]
    exact hb
  · have h := bilinear_continuousOn_of_finite_holder (by norm_num : (0 : ℝ) < 1 / 2) hS
    exact (HilbertVec.continuousLinearEquivVec d).continuous.comp_continuousOn h
  · let a := (3 : ℝ) ^ ((M : ℝ) / 2)
    let S := (pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g)).toReal
    have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
    have ha₂ : R = a * a := by
      dsimp only [R, a]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      rw [show (M : ℝ) / 2 + M / 2 = M by ring, Real.rpow_natCast]
    have hnon : 0 ≤ β * (3 : ℝ) ^ ((1 - β) * (M : ℝ)) *
        (pairingHolderSeminormOn (closure Q) (1 - β) (HilbertVec.ofVec ∘ g)).toReal :=
      mul_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg
    have h : a * S ≤ C * R * F := (le_add_of_nonneg_right hnon).trans hsizes
    apply (le_of_mul_le_mul_left _ ha)
    rw [ha₂] at h
    convert h using 1
    ring
  · have hcoef : 0 < β * (3 : ℝ) ^ ((1 - β) * (M : ℝ)) :=
      mul_pos hβ (Real.rpow_pos_of_pos (by norm_num) _)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hcoef).2
    rw [mul_comm]
    exact (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
      ENNReal.toReal_nonneg)).trans hsizes

end SpontaneousStochasticity.Deductions.Local
