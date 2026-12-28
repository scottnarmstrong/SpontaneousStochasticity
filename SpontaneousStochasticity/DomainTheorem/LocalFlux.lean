module

public import SpontaneousStochasticity.Interfaces.Domain
import SpontaneousStochasticity.Endpoint.DerivativeDensity
import SpontaneousStochasticity.Fractional.FrozenDuality
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # The flux and generator on a region of constancy -/

public section

namespace SpontaneousStochasticity.DomainTheorem

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace Set
open Interfaces.Domain
open scoped Distributions ENNReal SchwartzMap ComplexInnerProductSpace Topology

local notation "E" d => EuclideanSpace ℝ (Fin d)

private theorem domain_exists_local_cutoff {d : ℕ} (U : Opens (Vec d))
    {K : Set (Vec d)} (hK : IsCompact K) (hKU : K ⊆ (U : Set (Vec d))) :
    ∃ zeta : 𝓓(U, ℝ), K ⊆ interior {x | zeta x = 1} := by
  obtain ⟨W, hW, hKW, hWU⟩ :=
    hK.exists_isOpen_closure_subset (U.isOpen.mem_nhdsSet.2 hKU)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Vec d)).1 hK.isBounded
  let V := W ∩ Metric.ball 0 r
  have hV : IsOpen V := hW.inter Metric.isOpen_ball
  have hKV : K ⊆ V := subset_inter hKW hr
  have hclV : closure V ⊆ (U : Set (Vec d)) :=
    (closure_mono inter_subset_left).trans hWU
  have hb : Bornology.IsBounded V := Metric.isBounded_ball.subset inter_subset_right
  obtain ⟨Z, hZ, hKZ, hZV⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.2 hKV)
  obtain ⟨g, hg, _, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV isClosed_closure hZV
  have hgs : tsupport g = closure V := congrArg closure hs
  have hgc : HasCompactSupport g := by
    change IsCompact (tsupport g)
    exact hgs.symm ▸ hb.isCompact_closure
  let zeta : 𝓓(U, ℝ) := ⟨g, hg, hgc, hgs.symm ▸ hclV⟩
  refine ⟨zeta, hKZ.trans (interior_maximal ?_ hZ)⟩
  exact fun _ hx => (hone _).1 (subset_closure hx)

private theorem domain_flux_pairing_zero {d : ℕ} {U : Opens (Vec d)} {u zeta : Vec d → ℝ}
    {a theta : ℝ} {kappa : Vec d → Mat d} {psi : (E d) → Fin d → ℂ} {value : ℂ}
    (hu : ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a)
    (hz : ContDiff ℝ (⊤ : ℕ∞) zeta) (hzC : HasCompactSupport zeta)
    (hzU : tsupport zeta ⊆ (U : Set (Vec d)))
    (hpsi : ∀ x, WithLp.ofLp x ∉ interior {y | zeta y = 1} → ∀ i, psi x i = 0)
    (h : hasDomainFluxPairing theta kappa u zeta psi value) : value = 0 := by
  obtain ⟨w, D, b, B, hw, hDB, he⟩ := h
  let e : (E d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let f : (E d) → ℂ := fun x => Complex.ofReal (zeta (e x) * a)
  have heq : ∀ᵐ x ∂(volume : Measure (E d)), w x = f x := by
    have hu' := (ae_restrict_iff' U.isOpen.measurableSet).1 hu
    have hua := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hu'
    filter_upwards [hw, hua] with x hx hxe
    rw [hx]
    change Complex.ofReal (zeta (WithLp.ofLp x) * u (WithLp.ofLp x)) =
      Complex.ofReal (zeta (WithLp.ofLp x) * a)
    by_cases h : WithLp.ofLp x ∈ (U : Set (Vec d))
    · rw [hxe h]
    · have hzero : zeta (WithLp.ofLp x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz => h (hzU hz))
      rw [hzero, zero_mul, zero_mul]
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    Complex.ofRealCLM.contDiff.comp ((hz.comp e.contDiff).mul contDiff_const)
  have hfC : HasCompactSupport f := by
    change HasCompactSupport (Complex.ofRealCLM ∘ fun x => zeta (e x) * a)
    exact ((hzC.comp_homeomorph e.toHomeomorph).mul_right).comp_left (map_zero _)
  rw [he]
  apply Finset.sum_eq_zero
  intro i _
  let m := EuclideanSpace.single (𝕜 := ℝ) i 1
  let g : (E d) → ℂ := fun x => fderiv ℝ f x m
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hgC : HasCompactSupport g := hfC.fderiv_apply ℝ m
  let v := (hgC.toSchwartzMap hg).toLp 2 volume
  have hv : ∀ᵐ x ∂(volume : Measure (E d)), v x = g x :=
    (hgC.toSchwartzMap hg).coeFn_toLp 2 volume
  have hD := Endpoint.lineDerivOp_toTemperedDistribution_eq_of_contDiff
    (hf.of_le (by simp)) (show (⇑w) =ᵐ[volume] f from heq) m
    (show (⇑v) =ᵐ[volume] g from hv)
  have hDv := (hDB i).1
  rw [hD] at hDv
  rw [← Fractional.inner_eq_inner_opposite_besselPotential theta v (b i) (D i) (B i) hDv (hDB i).2.2,
    L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hv, (hDB i).2.1] with x hx hb
  by_cases hloc : WithLp.ofLp x ∈ interior {y | zeta y = 1}
  · have hz1 : ∀ᶠ y in 𝓝 (WithLp.ofLp x), zeta y = 1 :=
      mem_interior_iff_mem_nhds.mp hloc
    have hfe : f =ᶠ[𝓝 x] fun _ => Complex.ofReal a := by
      filter_upwards [(e.continuous.tendsto x).eventually hz1] with y hy
      change zeta (e y) = 1 at hy
      simp only [f, hy, one_mul]
    rw [hx, show g x = 0 by simp [g, hfe.fderiv_eq]]
    simp
  · rw [hb]
    simp only [hpsi x hloc, mul_zero, Finset.sum_const_zero, inner_zero_right, Pi.zero_apply]

/-- On a region where the resolvent is constant a.e., the dual flux pairing
with a compactly supported test vanishes. -/
theorem domain_zero_local_flux {d : ℕ} {U : Opens (Vec d)} {u : Vec d → ℝ}
    {a theta : ℝ} {kappa : Vec d → Mat d} {value : ℂ}
    (hu : ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a)
    (psi : 𝓓(U, EuclideanSpace ℝ (Fin d))) (zeta : 𝓓(U, ℝ))
    (hcut : tsupport (⇑psi) ⊆ interior {x | zeta x = 1})
    (h : hasDomainFluxPairing theta kappa u (⇑zeta)
      (fun x i => Complex.ofReal (psi (WithLp.ofLp x) i)) value) : value = 0 := by
  apply domain_flux_pairing_zero hu zeta.contDiff zeta.hasCompactSupport zeta.tsupport_subset ?_ h
  intro x hx i
  rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hcut hx'))]
  rfl

/-- The distributional divergence identity makes the generator zero locally on a
region of constancy. -/
theorem domain_local_generator_eq_zero {d : ℕ} {G U : Opens (Vec d)} (hUG : U ≤ G)
    {u f v : Lp ℝ 2 (volume.restrict (G : Set (Vec d)))} {kappa : Vec d → Mat d}
    {a theta : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), u x = a)
    (hfv : f = u - v)
    (hdiv : ∀ (phi zeta : 𝓓(G, ℝ)), tsupport (⇑phi) ⊆ interior {x | zeta x = 1} →
      hasDomainFluxPairing theta kappa (⇑u) (⇑zeta)
        (fun x i => Complex.ofReal (fderiv ℝ (⇑phi) (WithLp.ofLp x) (basisVec i)))
        (Complex.ofReal (-(∫ x in (G : Set (Vec d)), (u x - f x) * phi x)))) :
    ∀ᵐ x ∂volume.restrict (U : Set (Vec d)), v x = 0 := by
  have hv : MemLp (⇑v) 2 (volume.restrict (U : Set (Vec d))) :=
    (Lp.memLp v).mono_measure (Measure.restrict_mono hUG le_rfl)
  have hl : LocallyIntegrableOn (⇑v) (U : Set (Vec d)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hv.locallyIntegrable (by norm_num))
  apply (ae_restrict_iff' U.isOpen.measurableSet).2
  apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
  intro phi hphi hpc hsub
  let p : 𝓓(G, ℝ) := ⟨phi, hphi, hpc, hsub.trans hUG⟩
  obtain ⟨z, hz⟩ := domain_exists_local_cutoff U hpc.isCompact hsub
  let zG : 𝓓(G, ℝ) := ⟨z, z.contDiff, z.hasCompactSupport, z.tsupport_subset.trans hUG⟩
  have hpair := hdiv p zG hz
  have hzero := domain_flux_pairing_zero hu z.contDiff z.hasCompactSupport z.tsupport_subset
    (fun x hx i => by
      change Complex.ofReal (fderiv ℝ phi (WithLp.ofLp x) (basisVec i)) = 0
      rw [fderiv_of_notMem_tsupport ℝ (fun hy => hx (hz hy)), zero_apply,
        Complex.ofReal_zero]) hpair
  have hI : (∫ x in (G : Set (Vec d)), (u x - f x) * phi x) = 0 := by
    have h := congrArg Complex.re hzero
    simp only [Complex.ofReal_re, Complex.zero_re, neg_eq_zero] at h
    exact h
  have hsub' : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), u x - f x = v x := by
    rw [hfv]
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx, Pi.sub_apply, sub_sub_cancel]
  have hset : (∫ x, phi x • v x) =
      ∫ x in (G : Set (Vec d)), (u x - f x) * phi x := by
    calc
      _ = ∫ x in (G : Set (Vec d)), phi x • v x := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hp0 : phi x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hUG (hsub h)))
        rw [hp0, zero_smul]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hsub'] with x hx
        rw [hx, smul_eq_mul, mul_comm]
  exact hset.trans hI

end SpontaneousStochasticity.DomainTheorem
