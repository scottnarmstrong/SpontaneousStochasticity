module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Tiling.CubeCoordinates
public import SpontaneousStochasticity.Deductions.Pairing.Orders
import SpontaneousStochasticity.Deductions.Pairing.Physical
import SpontaneousStochasticity.Cellprob.CellEvent
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Domain.Close.MolecularLimit
import SpontaneousStochasticity.Domain.Close.SkewLimit
import SpontaneousStochasticity.Domain.Close.ViscousCutoff

/-! # Weak testing and the dyadic bound in Lemma 10.9 -/

public section

namespace SpontaneousStochasticity.Deductions.Pairing

open CurrentResults Domain Homogenization Interfaces.Domain MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology
open Cellprob Filter Function Homogenization.Book.Ch02 Set
variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

/-- A bounded subsequence of the dyadic costs exists before choosing any test. -/
private theorem exists_indices {K : ℕ → ℝ≥0∞} (hK : GoodFactors K) :
    ∃ I : ℕ → ℕ, StrictMono I ∧ (⨆ n, K (I n)) < ⊤ := by
  obtain ⟨B, I, hB, hI, hi⟩ := cellprob_bounded_dyadic_subsequence hK.2.1
  exact ⟨I, hI, (iSup_le hi).trans_lt hB⟩

/-- Increasing dyadic indices give viscosities converging to zero from above. -/
private theorem dyadic_tendsto {I : ℕ → ℕ} (hI : StrictMono I) :
    Tendsto (fun n => cellDyadicViscosity (I n)) atTop rightZero := by
  have ht : Tendsto cellDyadicViscosity atTop rightZero := by
    rw [rightZero, tendsto_comap_iff]
    change Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] (0 : ℝ))
    simp_rw [← inv_pow]
    exact tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)
  exact ht.comp hI.tendsto_atTop

/-- The dyadic viscosity belongs to its closed scale interval. -/
theorem dyadic_interval (i : ℕ) :
    (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ (cellDyadicViscosity i).1 ∧
      (cellDyadicViscosity i).1 ≤ (2 : ℝ) ^ (-(i : ℤ)) := by
  have he : (cellDyadicViscosity i).1 = (2 : ℝ) ^ (-(i : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    rfl
  rw [he]
  exact ⟨zpow_le_zpow_right₀ (by norm_num) (by omega), le_rfl⟩

private theorem gradient_component (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ν : PosReal) (M : ℕ+) {R T A F : ℝ} {B : ℝ → ℝ} (hB : ∀ s, 0 ≤ B s)
    (hr : 0 ≤ R) (hrt : R ≤ T)
    (hb : GradientBounds hg k ν M R (5 * γ / 4) A B)
    (z : H1Function (triadicCube d M : Set (Vec d)))
    (J : CurrentWithDivergence (triadicCube d M))
    (hJ : ‖J.1.2‖ ≤ 2 * F) (he : (currentEnergy hg k ν z J).toReal ≤ F ^ 2)
    (hf : 0 ≤ F) (i : Fin d) :
    HasSobolevNormLE (-(3 * γ / 4))
      ((triadicCube d M : Set (Vec d)).indicator (fun x => z.grad x i))
      (B (1 - 3 * γ / 4) * (Real.sqrt T * F + T * (2 * F))) := by
  let s := 1 - 3 * γ / 4
  have hs : 0 < s := by dsimp only [s]; linarith only [hg.2]
  have hs' : s < 1 - 5 * γ / 4 / 2 := by dsimp only [s]; linarith only [hg.1]
  obtain ⟨b, hb', hsum⟩ := (hb z J).2.2 s hs hs'
  have hi : b i ≤ Real.sqrt (∑ l, b l ^ 2) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (Finset.single_le_sum (fun l _ => sq_nonneg (b l)) (Finset.mem_univ i))))
  have hroot := (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq hf)
  have hc := hb' i
  rw [show s - 1 = -(3 * γ / 4) by dsimp only [s]; ring] at hc
  obtain ⟨U, V, hU, hV, hnorm⟩ := hc
  refine ⟨U, V, hU, hV, hnorm.trans (hi.trans (hsum.trans ?_))⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (Real.sqrt_le_sqrt hrt) hroot (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_le_mul hrt hJ (norm_nonneg _) (hr.trans hrt))) (hB s)

private theorem domain_gradient_test {G : Opens (Vec d)} (φ : 𝓓(G, ℝ)) :
    ∃ ψ : 𝓓(G, (EuclideanSpace ℝ (Fin d))), (∀ x i, ψ x i = fderiv ℝ (⇑φ) x (basisVec i)) ∧
      tsupport (⇑ψ) ⊆ tsupport (⇑φ) := by
  let ψ (x : Vec d) : (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 (fun i => fderiv ℝ (⇑φ) x (basisVec i))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_piLp' 2 (fun i => (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const)
  have hc : tsupport ψ ⊆ tsupport (⇑φ) := closure_minimal (fun x hx => by
    by_contra hn
    exact (notMem_support.mpr (by simp [ψ, Pi.zero_def, fderiv_of_notMem_tsupport ℝ hn])) hx) (isClosed_tsupport (⇑φ))
  exact ⟨⟨ψ, hψ, φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport ψ) hc,
    hc.trans φ.tsupport_subset⟩, fun _ _ => rfl, hc⟩

private theorem domain_viscous_divergence_pairing {G : Opens (Vec d)} (W : Domain d)
    (hWG : (W : Set (Vec d)) ⊆ (G : Set (Vec d))) (w : H1Function (G : Set (Vec d)))
    (ν : ℝ) (κ : Vec d → Mat d) (f v : ScalarL2 (G : Set (Vec d)))
    (J : CurrentWithDivergence (⟨W, W.isOpen⟩ : Opens (Vec d)))
    (hJ : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.1 x =
      HilbertVec.ofVec (matVecMul (ν • (1 : Mat d) + κ x) (w.grad x)))
    (hdiv : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.2 x = f x - v x)
    (φ : 𝓓(G, ℝ)) (hφW : tsupport (⇑φ) ⊆ (W : Set (Vec d))) :
    let ψ (x : Vec d) (i : Fin d) := fderiv ℝ (⇑φ) x (basisVec i)
    ν * (∫ x in (G : Set (Vec d)), vecDot (w.grad x) (ψ x)) +
      (∫ x in (G : Set (Vec d)), vecDot (matVecMul (κ x) (w.grad x)) (ψ x)) =
      -(∫ x in (G : Set (Vec d)), (v x - f x) * φ x) := by
  intro ψ
  let φW : 𝓓((⟨W, W.isOpen⟩ : Opens (Vec d)), ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, hφW⟩
  have hψ : MemVectorL2 (W : Set (Vec d)) ψ :=
    MemLp.of_eval fun i => by
      have hDi : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (⇑φ) x (basisVec i)) :=
        (φ.contDiff.fderiv_right (by simp)).clm_apply (contDiff_const (c := basisVec i))
      exact hDi.continuous.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
  have hwtest := J.2 φW
  change (∫ x in (W : Set (Vec d)), vecDot (fun i => J.1.1 x i) (ψ x)) =
    ∫ x in (W : Set (Vec d)), J.1.2 x * φ x at hwtest
  rw [domain_current_pairing_split hWG w ν κ J.1.1 hJ ψ hψ] at hwtest
  have hzero (x : Vec d) (hx : x ∉ (W : Set (Vec d))) : ψ x = 0 := by
    funext i
    change fderiv ℝ (⇑φ) x (basisVec i) = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hφW ht)), zero_apply]
  have hset (F : Vec d → ℝ) (hF : ∀ x ∉ (W : Set (Vec d)), F x = 0) :
      ∫ x in (W : Set (Vec d)), F x = ∫ x in (G : Set (Vec d)), F x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun H => hx (hWG H)))]
  rw [hset _ (fun x hx => by rw [hzero x hx, vecDot_zero_right]),
    hset _ (fun x hx => by rw [hzero x hx, vecDot_zero_right])] at hwtest
  calc
    _ = ∫ x in (W : Set (Vec d)), J.1.2 x * φ x := hwtest
    _ = ∫ x in (W : Set (Vec d)), -((v x - f x) * φ x) := by
      apply integral_congr_ae
      filter_upwards [hdiv] with x hx
      rw [hx, ← neg_mul, neg_sub]
    _ = _ := by
      rw [hset _ (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφW ht)),
        mul_zero, neg_zero]), integral_neg]

/-- The molecular part vanishes and the skew part converges on gradient tests. -/
theorem divergence [NeZero d] (hstream : StreamBounds)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    (K : ℕ → ℝ≥0∞) (A : ℝ) (B : ℝ → ℝ) (hB : ∀ s, 0 ≤ B s)
    (hb : ∀ i M, GradientBounds hg s (cellDyadicViscosity i) M
      ((3 : ℝ) ^ ((1 : ℝ) * M.val) * (K i).toReal) (5 * γ / 4) A B)
    (hK : GoodFactors K)
    (hG : isScalarGeneratorDomainSet G)
    (u y : ScalarL2 (G : Set (Vec d)))
    (ha : UnitApproximation (anchoredStream hg s) G u y)
    (hsob : ∀ r : ℝ, r < 1 - γ / 2 → ∀ ζ : 𝓓(G, ℝ),
      ∃ C, HasSobolevNormLE r (fun x => ζ x * u x) C)
    (φ : 𝓓(G, ℝ)) :
    let κ := anchoredStream hg s
    let T := fun x i => fderiv ℝ (⇑φ) x (basisVec i)
    IntegrableOn (fun x => y x * φ x) (G : Set (Vec d)) ∧
    IsCurrentPair γ κ u (tsupport (⇑φ)) T
      (-(∫ x in (G : Set (Vec d)), y x * φ x)) := by
  intro κ T
  let θ := 3 * γ / 4
  have hθ₁ : γ / 2 < θ := by dsimp [θ]; linarith [hg.1]
  have hθ₂ : θ < γ := by dsimp [θ]; linarith [hg.1]
  have hθ : 0 < θ := (half_pos hg.1).trans hθ₁
  obtain ⟨ζ, hφζ⟩ := domain_exists_supported_cutoff G φ.hasCompactSupport φ.tsupport_subset
  let ζ₀ : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, subset_univ _⟩
  obtain ⟨M, hζ, hmin⟩ := domain_smallest_centered_cube _ ζ.hasCompactSupport
  let Q := triadicCube d M
  have hW : Q ≤ G := by
    rcases hG with rfl | ⟨m, rfl⟩
    · exact le_top
    · exact hmin m ζ.tsupport_subset
  have hWG : (Q : Set (Vec d)) ⊆ (G : Set (Vec d)) := hW
  obtain ⟨I, hI, hfin⟩ := exists_indices hK
  let ν := fun n => cellDyadicViscosity (I n)
  have hν := dyadic_tendsto hI
  let f := u - y
  obtain ⟨z, hz, hn⟩ := ha
  let w := fun n => z (ν n)
  let v := fun n => (w n).toScalarL2
  have hv : Tendsto v atTop (𝓝 u) := hz.comp hν
  choose J hJ hdiv hnorm henergy using fun n =>
    physical_current hstream hg s M hW f (ν n) (w n) (hn _).1 (hn _).2.1 (hn _).2.2.1
  let R := (3 : ℝ) ^ ((1 : ℝ) * M.val) * (⨆ n, K (I n)).toReal
  let F := ‖f‖
  let C := B (1 - 3 * γ / 4) * (Real.sqrt R * F + R * (2 * F))
  have hC (n : ℕ) (i : Fin d) :
      HasSobolevNormLE (-θ) ((Q : Set (Vec d)).indicator (fun x => (w n).grad x i)) C := by
    have hrt : (3 : ℝ) ^ ((1 : ℝ) * M.val) * (K (I n)).toReal ≤ R :=
      mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hfin.ne (le_iSup (fun n => K (I n)) n)) (by positivity)
    exact gradient_component hg s (ν n) M hB (by positivity) hrt (hb (I n) M)
      ((w n).restrict Q.isOpen hW) (J n) (hnorm n) (henergy n) (norm_nonneg _) i
  obtain ⟨U, U₀, g, V, V₀, D, hU, _, hU₀, hV₀, hgr⟩ :=
    domain_cutoff_viscous_bessel_gradients hθ (by linarith only [hθ₂, hg.2])
      (cube_domain d M) hWG ζ₀ hζ v u hv w (fun _ => rfl) C ‖f‖ (fun n => (hn (ν n)).2.1) hC
  obtain ⟨ψ, hψ, hsupp⟩ := domain_gradient_test φ
  obtain ⟨a, ha'⟩ :=
    (locality hstream hg s hθ₁ hθ₂ (⇑u) (gradientBound u hsob θ hθ₁)).1 ψ
  have hpair := ha' ζ (hsupp.trans hφζ)
  simp only [hψ] at hpair
  obtain ⟨b, q, hb', hrep⟩ := domain_flux_pairing_representatives hpair U₀ V₀ hU₀ hV₀
  have hT (x : Vec d) (hx : x ∉ interior {x | ζ₀ x = 1}) : T x = 0 := by
    funext i
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i))
      (fderiv_of_notMem_tsupport ℝ (fun H => hx (hφζ H)))
  have hskew := domain_tendsto_physical_skew_pairing hWG ζ₀ hζ w (fun n => ⇑(v n)) κ
    (fun _ => T) (fun _ => hT) U U₀ hU g V (fun _ => b) (fun _ => q) V₀ q D
    hgr hV₀ (fun _ i => (hb' i).1) (fun _ i => (hb' i).2) (fun _ => tendsto_const_nhds)
  rw [← hrep] at hskew
  have hν' : Tendsto (fun n => (ν n).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hν).mono_right nhdsWithin_le_nhds
  have hTL : MemVectorL2 (G : Set (Vec d)) T :=
    MemLp.of_eval fun i => by
      have hDi : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (⇑φ) x (basisVec i)) :=
        (φ.contDiff.fderiv_right (by simp)).clm_apply (contDiff_const (c := basisVec i))
      exact hDi.continuous.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
  have hm := domain_molecular_pairing_tendsto_zero (fun n => (ν n).1) hν' (fun n => (ν n).2.le)
    w ‖f‖ (norm_nonneg _) (fun n => (hn (ν n)).2.2.1) (fun _ => T) (fun _ => hTL)
    ‖toHilbertVectorL2OfVecField hTL‖ (fun _ => le_rfl)
  have hφW : tsupport (⇑φ) ⊆ (Q : Set (Vec d)) := fun x hx =>
    hζ (subset_closure (mem_support.mpr (by
      have hh := interior_subset (s := {x | ζ x = 1}) (hφζ hx)
      change ζ x ≠ 0
      rw [show ζ x = 1 from hh]
      exact one_ne_zero)))
  have heq (n : ℕ) := domain_viscous_divergence_pairing
    ⟨Q, cube_domain d M, by
      rw [show (Q : Set (Vec d)) = _ from (Tiling.tiling_cubeDomain_origin_eq_triadicCube d M).symm]
      exact (cubeDomain _).nonempty⟩ hWG (w n) (ν n).1 κ f
    (v n) (J n) (hJ n) (hdiv n) φ hφW
  have hl : Tendsto (fun n => -(∫ x in (G : Set (Vec d)), (v n x - f x) * φ x))
      atTop (𝓝 (-(∫ x in (G : Set (Vec d)), (u x - f x) * φ x))) := by
    have hφL : MemLp (⇑φ) 2 (volume.restrict (G : Set (Vec d))) :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have H := (Current.current_pairing_tendsto hφL
      (hv.sub (tendsto_const_nhds (x := f)))).neg
    have hsub (a : ScalarL2 (G : Set (Vec d))) :
        (∫ x in (G : Set (Vec d)), (a - f) x * φ x) =
          ∫ x in (G : Set (Vec d)), (a x - f x) * φ x :=
      integral_congr_ae ((Lp.coeFn_sub a f).mono fun x hx => congrArg (· * φ x) hx)
    simpa only [hsub] using H
  have hsum := ((Complex.continuous_ofReal.tendsto 0).comp hm).add hskew
  have htarget := (Complex.continuous_ofReal.tendsto _).comp hl
  have hh : a = Complex.ofReal (-(∫ x in (G : Set (Vec d)), (u x - f x) * φ x)) := by
    apply tendsto_nhds_unique _ htarget
    simpa only [Complex.ofReal_zero, zero_add] using hsum.congr (fun n => by
      dsimp only [Function.comp_apply]
      rw [← Complex.ofReal_add]
      exact congrArg Complex.ofReal (heq n))
  have hφL : MemLp (⇑φ) 2 (volume.restrict (G : Set (Vec d))) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  refine ⟨(Lp.memLp y).integrable_mul hφL, θ, ζ, hθ₁, hθ₂, hφζ, ?_, a, hpair, ?_⟩
  · intro x hx
    unfold T
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  · rw [hh, Complex.ofReal_re]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u y] with x hx
    simp only [f, hx, Pi.sub_apply, sub_sub_cancel]

end SpontaneousStochasticity.Deductions.Pairing
