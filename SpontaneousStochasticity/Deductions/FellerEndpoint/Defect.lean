module

public import Homogenization.Geometry.ConvexDomain
public import Homogenization.Sobolev.H1.Definitions
public import SpontaneousStochasticity.Statements.Defs.CurrentWithDivergence
public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Domain.Close.CutoffProducts
import SpontaneousStochasticity.Domain.Close.DefectMultiplier
import SpontaneousStochasticity.Domain.Close.MolecularLimit
import SpontaneousStochasticity.Domain.Close.PotentialBounds
import SpontaneousStochasticity.Domain.Close.SkewLimit
import SpontaneousStochasticity.Domain.Close.ViscousBalance
import SpontaneousStochasticity.Domain.Close.ViscousCutoff
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # Local dissipation with bounds on a bounded region -/

public section

namespace SpontaneousStochasticity.Deductions.FellerEndpoint

open SpontaneousStochasticity.Domain
open Filter Function Homogenization Interfaces.Domain LineDeriv MeasureTheory
open Set TemperedDistribution TopologicalSpace
open scoped ComplexInnerProductSpace Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

/-- The local energy limit of Lemma 10.9 under a uniform local bound. The two terms in its value are the source pairing and the flux
tested against the potential times the cutoff gradient. -/
theorem local_viscous_defect_limit {gamma θ : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (s : OmegaReg d gamma) (hθ₁ : gamma / 2 < θ) (hθ₂ : θ < gamma)
    {G W : Opens (Vec d)} (hW : IsOpenBoundedConvexDomain (W : Set (Vec d))) (hWG : W ≤ G)
    (χ ζ : 𝓓(G, ℝ)) (hζW : tsupport (⇑ζ) ⊆ (W : Set (Vec d)))
    (hχζ : tsupport (⇑χ) ⊆ interior {x | ζ x = 1})
    (ν : ℕ → ℝ) (hν : Tendsto ν atTop (𝓝 0)) (hν₀ : ∀ n, 0 ≤ ν n)
    (f u : ScalarL2 (G : Set (Vec d))) (v : ℕ → ScalarL2 (G : Set (Vec d)))
    (hv : Tendsto v atTop (𝓝 u)) (w : ℕ → H1Function (G : Set (Vec d)))
    (J : ℕ → CurrentWithDivergence W)
    (hw : ∀ n, (w n).toScalarL2 = v n) (R : ℝ) (hR : 0 ≤ R)
    (hvf : ∀ n, ‖v n‖ ≤ R)
    (hE : ∀ n, 2 * ν n * ‖(w n).gradToHilbertVectorL2‖ ^ 2 ≤ R ^ 2)
    (hJ : ∀ n, ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), (J n).1.1 x =
      HilbertVec.ofVec (matVecMul (ν n • (1 : Mat d) + anchoredStream hg s x) ((w n).grad x)))
    (hdiv : ∀ n, ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), (J n).1.2 x = f x - v n x)
    (C : ℝ) (hgrad : ∀ n i, HasSobolevNormLE (-θ)
      ((W : Set (Vec d)).indicator (fun x => (w n).grad x i)) C) :
    ∃ a : ℂ, hasDomainFluxPairing θ (anchoredStream hg s) (⇑u) (⇑ζ)
      (fun x i => Complex.ofReal (u (WithLp.ofLp x) * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i))) a ∧
      Tendsto (fun n => ∫ x in (G : Set (Vec d)), χ x * ν n * vecNormSq ((w n).grad x)) atTop
        (𝓝 (-(∫ x in (G : Set (Vec d)), χ x * u x * (u x - f x)) - a.re)) := by
  let κ := anchoredStream hg s
  let ζ₀ : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, subset_univ _⟩
  have hθ : 0 < θ := by linarith only [hg.1, hθ₁]
  have hθ' : θ < 1 / 2 := by linarith only [hg.2, hθ₂]
  obtain ⟨U, U₀, g, V, V₀, D, hU, hUrepr, hU₀, hV₀, hgr⟩ :=
    domain_cutoff_viscous_bessel_gradients hθ (hθ'.trans (by norm_num)) hW hWG ζ₀ hζW
      v u hv w hw C R hvf hgrad
  have hweighted (n : ℕ) (i : Fin d) : besselPotential _ ℂ (-θ) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) (Lp.toTemperedDistributionCLM ℂ volume 2 (U n))) = Lp.toTemperedDistributionCLM ℂ volume 2 (V n i) :=
    (congrArg (besselPotential _ ℂ (-θ)) (hgr n i).1).trans (hgr n i).2.2.1
  obtain ⟨P, P₀, hP, hP₀, hPlim⟩ :=
    domain_potential_tendsto_Htheta hθ hθ' U U₀ hU V V₀ hweighted hV₀ D (fun n i => (hgr n i).2.2.2)
  obtain ⟨T, hT⟩ := domain_defect_test_multiplier hg s hθ hθ₂ χ
  choose b hb hB using fun n i => hT (U n) (P n) (hP n) i
  choose b₀ hb₀ hB₀ using fun i => hT U₀ P₀ hP₀ i
  let ψ (v : Vec d → ℝ) (x : Vec d) (i : Fin d) := v x * fderiv ℝ (⇑χ) x (basisVec i)
  have hψ (v : Vec d → ℝ) (x : Vec d) (hx : x ∉ interior {x | ζ x = 1}) : ψ v x = 0 := by
    funext i
    change v x * fderiv ℝ (⇑χ) x (basisVec i) = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hχζ ht)), zero_apply, mul_zero]
  have hb_repr (p : Vec d → ℝ) (y z : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)) (i : Fin d)
      (hy : ∀ᵐ x ∂volume, y x = Complex.ofReal (ζ (WithLp.ofLp x) * p (WithLp.ofLp x)))
      (hz : ∀ᵐ x ∂volume, z x = ∑ j, Complex.ofReal
        (κ (WithLp.ofLp x) j i * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec j)) * y x) :
      ∀ᵐ x ∂volume, z x =
        ∑ j, Complex.ofReal (κ (WithLp.ofLp x) j i) * Complex.ofReal (ψ p (WithLp.ofLp x) j) := by
    filter_upwards [hy, hz] with x hx hx'
    rw [hx', hx]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : WithLp.ofLp x ∈ tsupport (⇑χ)
    · have hζ : ζ (WithLp.ofLp x) = 1 := interior_subset (s := {x | ζ x = 1}) (hχζ h)
      simp only [hζ, one_mul, ψ, Complex.ofReal_mul]
      ring
    · simp only [ψ, fderiv_of_notMem_tsupport ℝ h, zero_apply, mul_zero, Complex.ofReal_zero, zero_mul]
  let a := ∑ i, ⟪V₀ i, T i P₀⟫
  refine ⟨a, ⟨U₀, V₀, b₀, fun i => T i P₀, hU₀,
    fun i => ⟨hV₀ i, hb_repr (⇑u) U₀ (b₀ i) i hU₀ (hb₀ i), hB₀ i⟩, rfl⟩, ?_⟩
  have ht := domain_tendsto_physical_skew_pairing hWG ζ₀ hζW w (fun n => ⇑(v n)) κ
    (fun n => ψ (⇑(v n))) (fun n => hψ (⇑(v n))) U U₀ hU g V b (fun n i => T i (P n))
    V₀ (fun i => T i P₀) D hgr hV₀ (fun n i => hb_repr (⇑(v n)) (U n) (b n i) i (hUrepr n) (hb n i))
    hB (fun i => ((T i).continuous.tendsto P₀).comp hPlim)
  have hskew := (Complex.continuous_re.tendsto a).comp ht
  change Tendsto (fun n => (Complex.ofReal
    (∫ x in (G : Set (Vec d)), vecDot (matVecMul (κ x) ((w n).grad x)) (ψ (⇑(v n)) x))).re)
      atTop (𝓝 a.re) at hskew
  simp only [Complex.ofReal_re] at hskew
  obtain ⟨M, hM, hψL⟩ := domain_cutoff_molecular_test χ
  choose hψmem hψnorm using hψL
  have hm := domain_molecular_pairing_tendsto_zero ν hν hν₀ w R hR hE
    (fun n => ψ (⇑(v n))) (fun n => hψmem (v n)) (M * R)
    (fun n => (hψnorm (v n)).trans (mul_le_mul_of_nonneg_left (hvf n) hM))
  have hr := domain_cutoff_product_tendsto χ hv (hv.sub (tendsto_const_nhds (x := f)))
  have he (v : ScalarL2 (G : Set (Vec d))) :
      (∫ x in (G : Set (Vec d)), χ x * v x * (v - f) x) =
        ∫ x in (G : Set (Vec d)), χ x * v x * (v x - f x) :=
    integral_congr_ae ((Lp.coeFn_sub v f).mono fun x hx => congrArg (fun z => χ x * v x * z) hx)
  simp only [he] at hr
  have hχW : tsupport (⇑χ) ⊆ (W : Set (Vec d)) := fun x hx =>
    hζW (subset_closure (mem_support.mpr (by
      have hh := interior_subset (s := {x | ζ x = 1}) (hχζ hx)
      rw [show ζ x = 1 from hh]
      exact one_ne_zero)))
  have hlim := (hr.neg.sub hm).sub hskew
  rw [sub_zero] at hlim
  exact hlim.congr fun n => (domain_viscous_defect_balance hWG (w n) (ν n) κ
    (Resolvent.killed_anchoredStream_skew hg s) f (v n) (hw n) (J n) (hJ n) (hdiv n) χ hχW).symm

end SpontaneousStochasticity.Deductions.FellerEndpoint
