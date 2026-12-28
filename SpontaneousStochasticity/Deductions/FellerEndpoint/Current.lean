module

public import SpontaneousStochasticity.Deductions.InterfacesCurrents
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Tiling.CubeCoordinates
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
import SpontaneousStochasticity.Deductions.Pairing.Physical
import SpontaneousStochasticity.Cellprob.CellEvent
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Domain.Close.MolecularLimit
import SpontaneousStochasticity.Domain.Close.SkewLimit
import SpontaneousStochasticity.Domain.Close.ViscousCutoff

/-! # Distributional currents of locally bounded weak approximations -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open SpontaneousStochasticity.Deductions.Pairing
open CurrentResults Domain Homogenization Interfaces.Domain MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology
open Cellprob Filter Function Homogenization.Book.Ch02 Set
variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}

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

/-- A uniform local negative Sobolev bound identifies the distributional divergence
of the limiting current. -/
theorem local_current_divergence [NeZero d] (hstream : StreamBounds)
    (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (s : OmegaReg d γ)
    (hQ : IsOpenBoundedConvexDomain (G : Set (Vec d))) (hne : (G : Set (Vec d)).Nonempty)
    (ν : ℕ → PosReal) (hν' : Tendsto (fun n => (ν n).1) atTop (𝓝 0))
    (f u : ScalarL2 (G : Set (Vec d))) (w : ℕ → H1Function (G : Set (Vec d)))
    (hv : Tendsto (fun n => (w n).toScalarL2) atTop (𝓝 u))
    (R : ℝ) (hR : 0 ≤ R) (hvR : ∀ n, ‖(w n).toScalarL2‖ ≤ R)
    (hE : ∀ n, 2 * (ν n).1 * ‖(w n).gradToHilbertVectorL2‖ ^ 2 ≤ R ^ 2)
    (J : ℕ → CurrentWithDivergence G)
    (hJ : ∀ n, ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), (J n).1.1 x =
      HilbertVec.ofVec (matVecMul ((ν n).1 • (1 : Mat d) + anchoredStream hg s x) ((w n).grad x)))
    (hdiv : ∀ n, ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), (J n).1.2 x = f x - (w n).toScalarL2 x)
    (C : ℝ) (hC : ∀ n i, HasSobolevNormLE (-(3 * γ / 4))
      ((G : Set (Vec d)).indicator (fun x => (w n).grad x i)) C)
    (hbound : ∀ ζ : 𝓓(G, ℝ), ∃ D, hasDomainGradientSobolevNormLE (-(3 * γ / 4))
      (fun x => ζ x * u x) D)
    (φ ζ : 𝓓(G, ℝ)) (hφζ : tsupport (⇑φ) ⊆ interior {x | ζ x = 1}) :
    hasDomainFluxPairing (3 * γ / 4) (anchoredStream hg s) (⇑u) (⇑ζ)
      (fun x i => Complex.ofReal (fderiv ℝ (⇑φ) (WithLp.ofLp x) (basisVec i)))
      (Complex.ofReal (-(∫ x in (G : Set (Vec d)), (u x - f x) * φ x))) := by
  let κ := anchoredStream hg s
  let θ := 3 * γ / 4
  let T (x : Vec d) (i : Fin d) := fderiv ℝ (⇑φ) x (basisVec i)
  let v := fun n => (w n).toScalarL2
  have hθ₁ : γ / 2 < θ := by dsimp [θ]; linarith [hg.1]
  have hθ₂ : θ < γ := by dsimp [θ]; linarith [hg.1]
  have hθ : 0 < θ := (half_pos hg.1).trans hθ₁
  let ζ₀ : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, subset_univ _⟩
  obtain ⟨U, U₀, g, V, V₀, D, hU, _, hU₀, hV₀, hgr⟩ :=
    domain_cutoff_viscous_bessel_gradients hθ (by linarith only [hθ₂, hg.2])
      hQ le_rfl ζ₀ ζ.tsupport_subset v u hv w (fun _ => rfl) C R hvR hC
  obtain ⟨ψ, hψ, hsupp⟩ := domain_gradient_test φ
  obtain ⟨a, ha'⟩ :=
    (locality hstream hg s hθ₁ hθ₂ (⇑u) hbound).1 ψ
  have hpair := ha' ζ (hsupp.trans hφζ)
  simp only [hψ] at hpair
  obtain ⟨b, q, hb', hrep⟩ := domain_flux_pairing_representatives hpair U₀ V₀ hU₀ hV₀
  have hT (x : Vec d) (hx : x ∉ interior {x | ζ₀ x = 1}) : T x = 0 := by
    funext i
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i))
      (fderiv_of_notMem_tsupport ℝ (fun H => hx (hφζ H)))
  have hskew := domain_tendsto_physical_skew_pairing le_rfl ζ₀ ζ.tsupport_subset w (fun n => ⇑(v n)) κ
    (fun _ => T) (fun _ => hT) U U₀ hU g V (fun _ => b) (fun _ => q) V₀ q D
    hgr hV₀ (fun _ i => (hb' i).1) (fun _ i => (hb' i).2) (fun _ => tendsto_const_nhds)
  rw [← hrep] at hskew
  have hTL : MemVectorL2 (G : Set (Vec d)) T :=
    MemLp.of_eval fun i => by
      have hDi : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (⇑φ) x (basisVec i)) :=
        (φ.contDiff.fderiv_right (by simp)).clm_apply (contDiff_const (c := basisVec i))
      exact hDi.continuous.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
  have hm := domain_molecular_pairing_tendsto_zero (fun n => (ν n).1) hν' (fun n => (ν n).2.le)
    w R hR hE (fun _ => T) (fun _ => hTL)
    ‖toHilbertVectorL2OfVecField hTL‖ (fun _ => le_rfl)
  have heq (n : ℕ) := domain_viscous_divergence_pairing
    ⟨G, hQ, hne⟩ le_rfl (w n) (ν n).1 κ f
    (v n) (J n) (hJ n) (hdiv n) φ φ.tsupport_subset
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
  rwa [hh] at hpair

end SpontaneousStochasticity.Deductions.FellerEndpoint
