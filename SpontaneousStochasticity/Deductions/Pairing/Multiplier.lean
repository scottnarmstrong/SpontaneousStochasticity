module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Domain.Close.BesselTest
import SpontaneousStochasticity.Domain.Close.FluxPairing
import SpontaneousStochasticity.Domain.Close.PairingLocality
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Endpoint.PositiveMultiplier
import SpontaneousStochasticity.Endpoint.NegativeMultiplier
public import SpontaneousStochasticity.Modulus.ShellGrowth
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Localized stream multipliers and compact tests of Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Pairing

open CurrentResults Domain Homogenization Interfaces.Domain MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

open Filter Modulus Endpoint Function Set Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

/-- The anchored stream estimates of Proposition 3.2. -/
@[expose] def StreamBounds : Prop :=
  (∀ {d : ℕ} {gamma : ℝ}
    (_hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma),
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d => ∑ m ∈ Finset.range N, j.1 (- (m : ℤ)) x)
      (fun x : Vec d => ∑' m : ℕ, j.1 (- (m : ℤ)) x) atTop ∧
    TendstoLocallyUniformly
      (fun N : ℕ => fun x : Vec d =>
        ∑ m ∈ Finset.range N, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0))
      (fun x : Vec d => ∑' m : ℕ, (j.1 ((m : ℤ) + 1) x - j.1 ((m : ℤ) + 1) 0)) atTop) ∧
  ∀ {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32),
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (j : OmegaReg d gamma) (A : ℝ), omegaRegWitness j.1 gamma A →
      (∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, vecNorm x < R → vecNorm y < R →
        let r := vecNorm (x - y)
        0 < r → r ≤ 1 / 2 →
        matrixOperatorNorm (anchoredStream hg j x - anchoredStream hg j y) ≤
          C * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma * Real.sqrt (Real.log (1 / r))) ∧
      (∀ x : Vec d, matrixOperatorNorm (anchoredStream hg j x) ≤
        C * A * Real.sqrt (1 + vecNorm x)) ∧
      (∀ (U : Set (Vec d)) [CompactSpace (closure U)] (m : ℤ) (R : ℝ), 1 ≤ R →
        ∀ x y : closure U, vecNorm x.1 < R → vecNorm y.1 < R →
        let r := vecNorm (x.1 - y.1)
        0 < r → r ≤ 1 / 2 →
        matrixOperatorNorm (CoarseObservables.localCutoff U m j.1 x -
          CoarseObservables.localCutoff U m j.1 y) ≤
          C * A * Real.sqrt (Real.log (2 + R)) * r ^ gamma * Real.sqrt (Real.log (1 / r)))

/-- The gap between orders absorbs the square root of the logarithm in Proposition 3.2. -/
private theorem logLoss {gamma β r : ℝ} (h : β < gamma) (hr : 0 < r) :
    r ^ gamma * Real.sqrt (Real.log (1 / r)) ≤ Real.sqrt (1 / (2 * (gamma - β))) * r ^ β := by
  let t := 2 * (gamma - β)
  have ht : 0 < t := by unfold t; linarith
  have hh := Real.log_le_rpow_div (div_nonneg zero_le_one hr.le) ht
  calc
    _ ≤ r ^ gamma * Real.sqrt ((1 / r) ^ t / t) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh) (Real.rpow_nonneg hr.le _)
    _ = _ := by
      rw [div_eq_mul_inv ((1 / r) ^ t), mul_comm ((1 / r) ^ t),
        Real.sqrt_mul (inv_nonneg.mpr ht.le), Real.sqrt_eq_rpow ((1 / r) ^ t),
        ← Real.rpow_mul (by positivity), one_div r, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
        mul_left_comm, ← Real.rpow_add hr, one_div t]
      rw [show gamma + -(t * (1 / 2)) = β by dsimp [t]; ring]

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Continuity follows from local uniform convergence of the two series in Proposition 3.2. -/
theorem streamContinuous (hstream : StreamBounds) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) : Continuous (anchoredStream hgamma j) := by
  obtain ⟨hl, hh⟩ := hstream.1 hgamma j
  exact (hl.continuous (Frequently.of_forall fun N =>
    continuous_finsetSum _ fun m _ => (j.1 (-(m : ℤ))).1.1.continuous)).add
    (hh.continuous (Frequently.of_forall fun N => continuous_finsetSum _
      fun m _ => (j.1 ((m : ℤ) + 1)).1.1.continuous.sub continuous_const))

/-- Localizing the stream preserves every strictly smaller positive Hölder exponent. -/
private theorem localizedModulus (hstream : StreamBounds) {gamma β : ℝ} (hβ : 0 < β) (hβg : β < gamma)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (χ : E → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcs : HasCompactSupport χ) :
    let b (x : E) := χ x • anchoredStream hg s (WithLp.ofLp x)
    Continuous b ∧ ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ (∀ x, ‖b x‖ ≤ M) ∧
      ∀ x y, ‖b x - b y‖ ≤ A * ‖x - y‖ ^ β := by
  intro b
  let κ (x : E) := anchoredStream hg s (WithLp.ofLp x)
  have hκ : Continuous κ := (streamContinuous hstream hg s).comp (PiLp.continuous_ofLp 2 _)
  have hb : Continuous b := hχ.continuous.smul hκ
  have hbs : HasCompactSupport b := hcs.smul_right
  obtain ⟨B, hB⟩ := hbs.exists_bound_of_continuous hb
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbM (x : E) : ‖b x‖ ≤ M := (hB x).trans (le_max_left _ _)
  obtain ⟨N, hN⟩ := hcs.exists_bound_of_continuous hχ.continuous
  let N' := max N 0
  have hN₀ : 0 ≤ N' := le_max_right _ _
  obtain ⟨K, hK⟩ := hχ.lipschitzWith_of_hasCompactSupport hcs (by simp)
  obtain ⟨r, hr⟩ := hcs.isCompact.isBounded.subset_ball (0 : E)
  let R := max 1 (r + 2)
  have hR : 1 ≤ R := le_max_left _ _
  obtain ⟨Z, hZ, hsharp⟩ := hstream.2 hg
  obtain ⟨S, hS⟩ := s.2
  obtain ⟨hinc, hgrowth, _⟩ := hsharp s S hS
  have hκnorm (y : E) (hy : ‖y‖ < R) : ‖κ y‖ ≤ Z * S * Real.sqrt (1 + R) :=
    ((Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans (hgrowth (WithLp.ofLp y))).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        change 1 + ‖y‖ ≤ 1 + R
        linarith only [hy])) (mul_nonneg hZ.le hS.1))
  let C := Z * S * Real.sqrt (Real.log (2 + R)) *
    Real.sqrt (1 / (2 * (gamma - β)))
  have hC : 0 ≤ C := by positivity [hS.1]
  let A := 4 * M + N' * C + (K : ℝ) * (Z * S * Real.sqrt (1 + R))
  have hA : 0 ≤ A := by positivity [hS.1]
  refine ⟨hb, A, M, hA, hM, hbM, ?_⟩
  have hβ₁ := hβg.le.trans (hg.2.trans (by norm_num : (1 : ℝ) / 32 ≤ 1))
  have hA4 : 4 * M ≤ A :=
    (le_add_of_nonneg_right (mul_nonneg hN₀ hC)).trans
      (le_add_of_nonneg_right (by positivity [hS.1]))
  intro x y
  have hmod₀ : 0 ≤ ‖x - y‖ ^ β := by positivity
  by_cases he : x = y
  · rw [he, sub_self, norm_zero]
    exact mul_nonneg hA (by positivity)
  by_cases hxy : ‖x - y‖ ≤ 1 / 2
  swap
  · have hh := (norm_sub_le (b x) (b y)).trans (add_le_add (hbM x) (hbM y))
    have hr : (1 : ℝ) / 2 ≤ ‖x - y‖ ^ β :=
      ((Real.rpow_one (1 / 2)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ₁)).trans
          (Real.rpow_le_rpow (by norm_num) (le_of_not_ge hxy) hβ.le)
    exact hh.trans ((show M + M ≤ A * (1 / 2) by linarith only [hA4]).trans
      (mul_le_mul_of_nonneg_left hr hA))
  have hlocal (p q' : E) (hp : χ p ≠ 0) (hpq : p ≠ q') (hsep : ‖p - q'‖ ≤ 1 / 2) :
      ‖b p - b q'‖ ≤ A * ‖p - q'‖ ^ β := by
    have hpball : p ∈ Metric.ball 0 r := hr (subset_closure hp)
    rw [Metric.mem_ball, dist_zero_right] at hpball
    have hpR : ‖p‖ < R := by dsimp [R]; linarith only [hpball, le_max_right (1 : ℝ) (r + 2)]
    have hqR : ‖q'‖ < R := by
      have hh := norm_le_norm_sub_add q' p
      rw [norm_sub_rev q' p] at hh
      dsimp [R]
      linarith only [hpball, hsep, hh, le_max_right (1 : ℝ) (r + 2)]
    have hd : 0 < ‖p - q'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    have hinc' : ‖κ p - κ q'‖ ≤ C * ‖p - q'‖ ^ β := by
      have h := hinc R hR (WithLp.ofLp p) (WithLp.ofLp q') hpR hqR hd hsep
      have hh := (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _).trans h
      change ‖κ p - κ q'‖ ≤ Z * S * Real.sqrt (Real.log (2 + R)) *
        ‖p - q'‖ ^ gamma * Real.sqrt (Real.log (1 / ‖p - q'‖)) at hh
      rw [mul_assoc] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (logLoss hβg hd)
        (by positivity [hS.1])).trans_eq (by dsimp only [C]; ring))
    have hlip : ‖χ p - χ q'‖ ≤ (K : ℝ) * ‖p - q'‖ := by
      simpa only [dist_eq_norm] using hK.dist_le_mul p q'
    have hmod : ‖p - q'‖ ≤ ‖p - q'‖ ^ β :=
      (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hd
        (hsep.trans (by norm_num)) hβ₁)
    have hcut := hlip.trans (mul_le_mul_of_nonneg_left hmod K.2)
    calc
      _ ≤ ‖χ p‖ * ‖κ p - κ q'‖ + ‖χ p - χ q'‖ * ‖κ q'‖ := by
        have hsplit : b p - b q' = χ p • (κ p - κ q') + (χ p - χ q') • κ q' := by
          change χ p • κ p - χ q' • κ q' = _
          rw [smul_sub, sub_smul]
          abel
        rw [hsplit]
        simpa only [norm_smul] using norm_add_le (χ p • (κ p - κ q')) ((χ p - χ q') • κ q')
      _ ≤ N' * (C * ‖p - q'‖ ^ β) +
          ((K : ℝ) * ‖p - q'‖ ^ β) * (Z * S * Real.sqrt (1 + R)) :=
        add_le_add (mul_le_mul ((hN _).trans (le_max_left _ _)) hinc' (norm_nonneg _) hN₀)
          (mul_le_mul hcut (hκnorm q' hqR) (norm_nonneg _) (mul_nonneg K.2 (by positivity)))
      _ ≤ _ := by
        have hnon : 0 ≤ ‖p - q'‖ ^ β := by positivity
        calc
          _ = (N' * C + (K : ℝ) * (Z * S * Real.sqrt (1 + R))) * ‖p - q'‖ ^ β := by ring
          _ ≤ A * ‖p - q'‖ ^ β :=
            mul_le_mul_of_nonneg_right (by dsimp only [A]; linarith only [hM]) hnon
  by_cases hx : χ x = 0
  · by_cases hy : χ y = 0
    · change ‖χ x • κ x - χ y • κ y‖ ≤ _
      rw [hx, hy, zero_smul, zero_smul, sub_self, norm_zero]
      exact mul_nonneg hA hmod₀
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact hlocal y x hy (Ne.symm he) (by simpa only [norm_sub_rev] using hxy)
  · exact hlocal x y hx he hxy

open Endpoint Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Matrix.Norms.Elementwise

/-- Each component of the cutoff anchored stream is a bounded Hölder
multiplier at any order strictly below the stream exponent. -/
theorem holder (hstream : StreamBounds) {gamma β : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (hβ : 0 < β) (hβg : β < gamma) {G : Opens (Vec d)} (η : 𝓓(G, ℝ)) :
    let A (x : (EuclideanSpace ℝ (Fin d))) (i j : Fin d) := η (WithLp.ofLp x) * anchoredStream hg s (WithLp.ofLp x) i j
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x i j, ‖A x i j‖ ≤ M) ∧
      ∀ x y i j, ‖A y i j - A x i j‖ ≤ M * ‖y - x‖ ^ β := by
  intro A
  let f : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let a : (EuclideanSpace ℝ (Fin d)) → ℝ := η ∘ f
  let K (x : (EuclideanSpace ℝ (Fin d))) := a x • anchoredStream hg s (WithLp.ofLp x)
  obtain ⟨_, L, R, hL, hR, hbound, hmod⟩ :=
    localizedModulus hstream hβ hβg hg s a (η.contDiff.comp f.contDiff)
      (η.hasCompactSupport.comp_homeomorph f.toHomeomorph)
  refine ⟨max R L, hR.trans (le_max_left _ _), fun x i j => ?_, fun x y i j => ?_⟩
  · exact (Matrix.norm_entry_le_entrywise_sup_norm (K x) (i := i) (j := j)).trans
      ((hbound x).trans (le_max_left _ _))
  · exact (Matrix.norm_entry_le_entrywise_sup_norm (K y - K x) (i := i) (j := j)).trans
      ((hmod y x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- The subcritical pairing of a compact vector test is independent of the
choice of primitive cutoff, and each compact localization of the flux exists
uniquely. The local gradient membership is the input from Step 2. -/
theorem locality (hstream : StreamBounds) {gamma θ : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (s : OmegaReg d gamma)
    (hθ₁ : gamma / 2 < θ) (hθ₂ : θ < gamma) {G : Opens (Vec d)} (u : Vec d → ℝ)
    (hgrad : ∀ ζ : 𝓓(G, ℝ), ∃ C, hasDomainGradientSobolevNormLE (-θ) (fun x => ζ x * u x) C) :
    let κ := anchoredStream hg s
    (∀ ψ : 𝓓(G, (EuclideanSpace ℝ (Fin d))), ∃ value : ℂ, ∀ ζ : 𝓓(G, ℝ),
      tsupport (⇑ψ) ⊆ interior {x | ζ x = 1} →
        hasDomainFluxPairing θ κ u (⇑ζ)
          (fun x i => Complex.ofReal (ψ (WithLp.ofLp x) i)) value) ∧
    ∀ η : 𝓓(G, ℝ), ∃! J, isLocalizedDomainFlux θ κ u η J := by
  intro κ
  have hθ : 0 < θ := by linarith only [hg.1, hθ₁]
  obtain ⟨β, hβθ, hβg⟩ := exists_between hθ₂
  have hβ : β ≤ 1 := by linarith only [hg.2, hβg]
  have hβ₀ := hθ.trans hβθ
  constructor
  · intro ψ
    obtain ⟨η, hη⟩ := domain_exists_supported_cutoff G ψ.hasCompactSupport ψ.tsupport_subset
    obtain ⟨M, hM, hA, hAH⟩ := holder hstream hg s hβ₀ hβg η
    obtain ⟨_, w, D, hw, hD, _⟩ := hgrad η
    let f : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
    let test (i : Fin d) : (EuclideanSpace ℝ (Fin d)) → ℂ := fun x => Complex.ofReal (ψ (f x) i)
    let e (i : Fin d) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    have htest (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (test i) :=
      Complex.ofRealCLM.contDiff.comp ((e i).contDiff.comp (ψ.contDiff.comp f.contDiff))
    have hc (i : Fin d) : HasCompactSupport (test i) :=
      ((ψ.hasCompactSupport.comp_homeomorph f.toHomeomorph).comp_left
        (g := e i) (map_zero (e i))).comp_left (g := Complex.ofReal) Complex.ofReal_zero
    let φ (i : Fin d) := (hc i).toSchwartzMap (htest i)
    let p (i : Fin d) := (φ i).toLp 2 volume
    let q (i : Fin d) := (SchwartzMap.fourierMultiplierCLM ℂ
      (fun x : (EuclideanSpace ℝ (Fin d)) => Complex.ofReal ((1 + ‖x‖ ^ 2) ^ (θ / 2))) (φ i)).toLp 2 volume
    have hp (i : Fin d) : ∀ᵐ x ∂volume, p i x = test i x := (φ i).coeFn_toLp 2 volume
    have hq (i : Fin d) : besselPotential _ ℂ θ (Lp.toTemperedDistributionCLM ℂ volume 2 (p i)) = Lp.toTemperedDistributionCLM ℂ volume 2 (q i) := domain_bessel_schwartz_toLp θ (φ i)
    let A (x : (EuclideanSpace ℝ (Fin d))) (i j : Fin d) := η (WithLp.ofLp x) * κ (WithLp.ofLp x) i j
    have hsupp (x : (EuclideanSpace ℝ (Fin d))) (hx : WithLp.ofLp x ∉ tsupport (⇑ψ)) (i : Fin d) : test i x = 0 := by
      change Complex.ofReal (ψ (WithLp.ofLp x) i) = 0
      rw [image_eq_zero_of_notMem_tsupport hx]
      rfl
    have he (x : (EuclideanSpace ℝ (Fin d))) (i j : Fin d) (hx : test i x ≠ 0) : A x i j = κ (WithLp.ofLp x) i j := by
      have hx' : WithLp.ofLp x ∈ tsupport (⇑ψ) := by
        by_contra hn
        exact hx (hsupp x hn i)
      have hv : η (WithLp.ofLp x) = 1 := interior_subset (s := {x | η x = 1}) (hη hx')
      simp only [A, hv, one_mul]
    obtain ⟨value, hv⟩ :=
      domain_flux_pairing_from_multiplier hθ hβθ hβ κ A M hM hA hAH u (⇑η) w D hw hD
        (fun x i => test i x) p q hp hq he
    refine ⟨value, fun ζ hζ => ?_⟩
    obtain ⟨C, hC⟩ := hgrad ζ
    exact domain_flux_pairing_change_cutoff ψ.hasCompactSupport.isCompact hη hζ hsupp hC hv
  · intro η
    obtain ⟨ζ, hζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport η.tsupport_subset
    obtain ⟨_, w, D, hw, hD, _⟩ := hgrad ζ
    obtain ⟨M, hM, hA, hAH⟩ := holder hstream hg s hβ₀ hβg η
    obtain ⟨J, hJ, hpair⟩ := domain_flux_at_fixed_cutoff hθ hβθ hβ η ζ κ M hM hA hAH
      u w D hw hD
    have hj : isLocalizedDomainFlux θ κ u η J := by
      refine ⟨hJ, fun ζ' hζ' i φ => ?_⟩
      obtain ⟨C, hC⟩ := hgrad ζ'
      refine domain_flux_pairing_change_cutoff η.hasCompactSupport.isCompact hζ hζ' ?_ hC (hpair i φ)
      intro x hx j
      simp only [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul, ite_self]
    exact ⟨J, hj, fun _ hj' => domain_localized_flux_unique hj' hj⟩

end SpontaneousStochasticity.Deductions.Pairing
