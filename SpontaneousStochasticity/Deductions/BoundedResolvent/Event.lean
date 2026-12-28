module

public import SpontaneousStochasticity.Deductions.BoundedResolvent.Depth
public import SpontaneousStochasticity.Deductions.BoundedResolvent.Interior

/-! # The common cutoff regularity event at the maximal allowed exponent -/

public section

namespace SpontaneousStochasticity.Deductions.BoundedResolvent

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter Set Yaglom Cellprob
open scoped ENNReal Topology

/-- The constant of Proposition 2.2 is fixed before disorder. At its upper
exponent, every rational cube has a bounded-depth dyadic subsequence on a
single measurable event on which the interior estimate holds for every datum. -/
theorem interior_event (hReg : type_of% (@CutoffRegularity.cutoff_regularity))
    (d : ℕ) [NeZero d] (c : ℝ) (hc : 0 < c) :
    let C := UniformRates.regularityConstant d c hc
    1 ≤ C ∧ ∃ g : {x : ℝ // 0 < x ∧ x ≤ 1 / 32}, C * Real.sqrt g.1 ≤ 1 / 4 ∧
      ∀ γ : ℝ, ∀ hγ : 0 < γ ∧ γ ≤ g.1, ∀ P : ProbabilityMeasure (ShellSequence d),
        ∀ hP : ShellLaw d γ c P,
        let hg := And.intro hγ.1 (hγ.2.trans g.2.2)
        let α := 1 - C * Real.sqrt γ
        ∃ E : Set (ShellSequence d), MeasurableSet E ∧ P.toMeasure E = 1 ∧
          ∃ X : (Fin d → ℚ) → ℤ → ℕ → ShellSequence d → ℕ,
            ∀ k : OmegaReg d γ, k.1 ∈ E →
              (∀ q m, ∃ N : ℕ, ∃ I : ℕ → ℕ, StrictMono I ∧ ∀ i, X q m (I i) k.1 ≤ N) ∧
              ∀ q m i, InteriorEstimate (anchoredStream hg k) (fun l => (q l : ℝ)) m
                (cellDyadicViscosity i).1 α C (X q m i k.1) (effectiveDiffusivity P hP m (cellDyadicViscosity i)).1 := by
  intro C
  let r := hReg d c hc
  let kC := r.choose
  let C1 := r.choose_spec.choose
  let g0 := r.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨_, _, hC, hg0, hgcap, hcap, hreg⟩ := r.choose_spec.choose_spec.choose_spec.choose_spec
  have hC' : 1 ≤ C := hC
  refine ⟨hC', ⟨g0, hg0, hgcap⟩, hcap, ?_⟩
  intro γ hγ P hP hg α
  have hCpos : 0 < C := zero_lt_one.trans_le hC'
  have halpha : 0 < α := by
    have hb := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ.2) hCpos.le).trans hcap
    dsimp [α]; linarith only [hb]
  have halpha₁ : α < 1 := by
    have hb := mul_pos hCpos (Real.sqrt_pos.mpr hγ.1)
    dsimp [α]; linarith only [hb]
  let X (q : Fin d → ℚ) (m : ℤ) (i : ℕ) :=
    CutoffRegularity.literalCutoffDepth hP (cellDyadicViscosity i) C1 α kC m (fun l => (q l : ℝ))
  have hdata (q : Fin d → ℚ) (m : ℤ) (i : ℕ) :=
    hreg hP hγ.2 m (fun l => (q l : ℝ)) (cellDyadicViscosity i) α halpha (by rfl)
  have hDepth (q : Fin d → ℚ) (m : ℤ) :
      ∀ᵐ j ∂P.toMeasure, ∃ N : ℕ, ∃ I : ℕ → ℕ, StrictMono I ∧ ∀ i, X q m (I i) j ≤ N := by
    apply ae_bounded_subsequence P.toMeasure (X q m) (fun i => (hdata q m i).2.2.1)
      _ (depth_tail_tendsto hCpos hγ.1 halpha₁)
    intro n i
    exact (hdata q m i).2.2.2.2.1 n
  have hEst (q : Fin d → ℚ) (m : ℤ) (i : ℕ) : ∀ᵐ j ∂P.toMeasure,
      ∃ hj : j ∈ OmegaReg d γ, InteriorEstimate (anchoredStream hg ⟨j, hj⟩)
        (fun l => (q l : ℝ)) m (cellDyadicViscosity i).1 α C (X q m i j)
        (effectiveDiffusivity P hP m (cellDyadicViscosity i)).1 := by
    filter_upwards [(hdata q m i).2.2.2.2.2] with j hj
    obtain ⟨_, hjreg, hmain⟩ := hj
    refine ⟨hjreg, ?_⟩
    have he := hmain true none (by simp)
    simp only [Option.elim, ite_true, one_smul] at he
    intro a ha w hw
    let V := openCube (fun l => (q l : ℝ)) ((3 : ℝ) ^ (m - 1))
    obtain ⟨v, hvae, hvc, _, hVH⟩ := (he a ha w hw V (Or.inl rfl)).1
    exact ⟨v, hvae, hvc, hVH⟩
  have hall := (ae_all_iff.mpr (fun q => ae_all_iff.mpr (hDepth q))).and
    (ae_all_iff.mpr (fun q => ae_all_iff.mpr (fun m => ae_all_iff.mpr (hEst q m))))
  obtain ⟨E, hfull, hEm, hE⟩ := hall.exists_measurable_mem
  refine ⟨E, hEm, (mem_ae_iff_prob_eq_one hEm).mp hfull, X, ?_⟩
  intro k hk
  refine ⟨(hE k.1 hk).1, ?_⟩
  intro q m i
  obtain ⟨hj, he⟩ := (hE k.1 hk).2 q m i
  exact he

end SpontaneousStochasticity.Deductions.BoundedResolvent
