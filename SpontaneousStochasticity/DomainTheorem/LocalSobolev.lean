module

public import SpontaneousStochasticity.Statements.Defs.MemLocalSobolev
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Local Sobolev membership and the whole-space exclusion -/

public section

namespace SpontaneousStochasticity.DomainTheorem

open Filter Homogenization MeasureTheory TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap

private theorem domain_hasSobolevNormLE_congr {d : ℕ} {s C : ℝ} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume] g) (hf : HasSobolevNormLE s f C) : HasSobolevNormLE s g C := by
  obtain ⟨u, v, hu, hv, hC⟩ := hf
  have he := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp h
  refine ⟨u, v, ?_, hv, hC⟩
  filter_upwards [hu, he] with x hx hxe
  exact hx.trans (congrArg Complex.ofReal hxe)

private theorem domain_hasSobolevNormLE_smooth {d : ℕ} (s : ℝ) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∃ C, HasSobolevNormLE s f C := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let g : E → ℂ := Complex.ofRealCLM ∘ f ∘ e
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp (hf.comp e.contDiff)
  have hgc : HasCompactSupport g :=
    (hc.comp_homeomorph e.toHomeomorph).comp_left (map_zero Complex.ofRealCLM)
  let w := hgc.toSchwartzMap hg
  obtain ⟨v, hv⟩ := w.memSobolev (s := s) (p := 2)
  refine ⟨‖v‖, w.toLp 2, v, ?_, ?_, le_rfl⟩
  · change (w.toLp 2 volume : E → ℂ) =ᵐ[volume] (w : E → ℂ)
    exact w.coeFn_toLp 2 volume
  · rwa [Lp.toTemperedDistribution_toLp_eq]

/-- Every smooth representative gives membership at every order on the open set. -/
theorem domain_memLocalSobolev_of_smooth {d : ℕ} {U : Opens (Vec d)}
    {u f : Vec d → ℝ} (s : ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (U : Set (Vec d)))
    (hu : u =ᵐ[volume.restrict (U : Set (Vec d))] f) : MemLocalSobolev s U u := by
  intro zeta
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => zeta x * f x) := by
    apply contDiff_of_contDiffOn_union_of_isOpen (s := (U : Set (Vec d)))
      (t := (tsupport (⇑zeta))ᶜ)
    · exact zeta.contDiff.contDiffOn.mul hf
    · exact (contDiffOn_congr (f := fun _ => (0 : ℝ)) (f₁ := fun x => zeta x * f x) (by
        intro x hx
        have hz : zeta x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hz, zero_mul])).mpr contDiffOn_const
    · apply Set.eq_univ_of_forall
      intro x
      by_cases hx : x ∈ tsupport (⇑zeta)
      · exact Or.inl (zeta.tsupport_subset hx)
      · exact Or.inr hx
    · exact U.isOpen
    · exact isClosed_closure.isOpen_compl
  obtain ⟨C, hC⟩ := domain_hasSobolevNormLE_smooth s hs zeta.hasCompactSupport.mul_right
  refine ⟨C, domain_hasSobolevNormLE_congr ?_ hC⟩
  have hu' := (ae_restrict_iff' U.isOpen.measurableSet).1 hu
  filter_upwards [hu'] with x hx
  by_cases h : x ∈ (U : Set (Vec d))
  · rw [hx h]
  · have hz : zeta x = 0 := zeta.zero_on_compl h
    rw [hz, zero_mul, zero_mul]

/-- Local Bessel membership decreases with the order. -/
theorem domain_memLocalSobolev_mono {d : ℕ} {U : Opens (Vec d)} {u : Vec d → ℝ}
    {s t : ℝ} (hst : s ≤ t) (h : MemLocalSobolev t U u) : MemLocalSobolev s U u := by
  intro zeta
  obtain ⟨_, w, v, hw, hv, _⟩ := h zeta
  have ht : MemSobolev t 2 (Lp.toTemperedDistribution w) := ⟨v, hv⟩
  obtain ⟨v', hv'⟩ := ht.mono hst
  exact ⟨‖v'‖, w, v', hw, hv', le_rfl⟩

/-- A square-integrable constant on the full Euclidean space is zero. -/
theorem domain_wholeSpace_eq_zero_of_ae_const {d : ℕ} (hd : 0 < d)
    (u : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Vec d)) : Set (Vec d))))
    {a : ℝ} (hu : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (Vec d)) : Set (Vec d)), u x = a) :
    u = 0 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hm := (memLp_congr_ae hu).mp (Lp.memLp u)
  rw [Opens.coe_top, Measure.restrict_univ] at hm
  have ha : a = 0 := by
    rcases (memLp_const_iff (by norm_num) (by norm_num)).mp hm with h | h
    · exact h
    · have htop : volume (Set.univ : Set (Vec d)) = ⊤ := by
        rw [volume_pi, ← Set.pi_univ, Measure.pi_pi]
        simp only [Real.volume_univ]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        simp [hd.ne']
      exact False.elim (not_lt_of_ge htop.ge h)
  apply Lp.ext
  filter_upwards [hu, Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens (Vec d)) : Set (Vec d)))]
    with x hx hx0
  exact (hx.trans ha).trans hx0.symm

end SpontaneousStochasticity.DomainTheorem
