module

public import SpontaneousStochasticity.Deductions.Commutator.Bands
import SpontaneousStochasticity.Fractional.BesselNorm

/-! # Convergence of sharp Fourier sums in the subcritical Sobolev spaces -/

public section

namespace SpontaneousStochasticity.Deductions.Commutator

open MeasureTheory FourierTransform Endpoint
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume

open Filter TemperedDistribution
open scoped Topology SchwartzMap

theorem shell_cover : (⋃ l, shell (d := d) l) = Set.univ := by
  ext ξ
  have he : ∃ l : ℕ, ‖ξ‖ < (2 : ℝ) ^ (l+1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))⟩
  classical
  refine iff_of_true (Set.mem_iUnion.mpr ⟨Nat.find he, ?_⟩) trivial
  refine ⟨?_, Nat.find_spec he⟩
  by_cases hz : Nat.find he = 0
  · exact Or.inl hz
  right
  by_contra! h
  cases h0 : Nat.find he with
  | zero => contradiction
  | succ k =>
    rw [h0] at h
    exact Nat.find_min he (show k < Nat.find he by omega) h

theorem fourier_partial (u : L²) (s : Finset ℕ) :
    (𝓕 (∑ l ∈ s, band u l) : L²) =ᵐ[volume]
      (⋃ l ∈ s, shell l).indicator (𝓕 u : L²) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact Lp.coeFn_zero ℂ 2 volume
  | @insert l s hl ih =>
    rw [Finset.sum_insert hl, FourierAdd.fourier_add]
    have he : (⋃ k ∈ insert l s, shell (d := d) k) = shell l ∪ ⋃ k ∈ s, shell k := by
      ext ξ
      simp
    rw [he]
    filter_upwards [Lp.coeFn_add (𝓕 (band u l) : L²) (𝓕 (∑ k ∈ s, band u k) : L²),
      fourier_band u l, ih] with ξ h hx hy
    simp only [Pi.add_apply, hx, hy] at h
    rw [h]
    by_cases hm : ξ ∈ shell l
    · have hnot : ξ ∉ ⋃ k ∈ s, shell k := by
        intro hmem
        obtain ⟨k, hk, hξ⟩ := Set.mem_iUnion₂.mp hmem
        exact Set.disjoint_left.mp (shell_disjoint (show l ≠ k by rintro rfl; contradiction)) hm hξ
      simp [hm, hnot]
    · simp [Set.indicator, hm]

/-- Sharp partial sums converge in the Plancherel norm. -/
theorem sum_bands (u : L²) : HasSum (band u) u := by
  have hi := hasSum_integral_iUnion shell_measurable shell_disjoint
    ((Lp.memLp (𝓕 u : L²)).integrable_norm_pow (by norm_num)).integrableOn
  rw [shell_cover, Measure.restrict_univ] at hi
  have h (s : Finset ℕ) :
      ‖(∑ l ∈ s, band u l) - u‖ ^ 2 =
        (∫ ξ : E, ‖(𝓕 u) ξ‖ ^ 2) - ∑ l ∈ s, ∫ ξ in shell l, ‖(𝓕 u) ξ‖ ^ 2 := by
    have hmeas : MeasurableSet (⋃ i ∈ s, shell (d := d) i) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => shell_measurable i
    rw [← Lp.norm_fourier_eq, ← real_inner_self_eq_norm_sq, L2.inner_def,
      ← integral_biUnion_finset s (fun i _ => shell_measurable i)
        (shell_disjoint.set_pairwise _) (fun i _ =>
          ((Lp.memLp (𝓕 u : L²)).integrable_norm_pow (by norm_num)).integrableOn),
      ← integral_indicator hmeas,
      ← integral_sub ((Lp.memLp (𝓕 u : L²)).integrable_norm_pow (by norm_num))
        (((Lp.memLp (𝓕 u : L²)).integrable_norm_pow (by norm_num)).indicator
          hmeas),
      show 𝓕 ((∑ l ∈ s, band u l) - u) = (𝓕 (∑ l ∈ s, band u l) - 𝓕 u : L²) from (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (𝓕 (∑ l ∈ s, band u l) : L²) (𝓕 u : L²),
      fourier_partial u s] with ξ hx hy
    rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply, hy]
    by_cases hm : ξ ∈ ⋃ l ∈ s, shell l <;> simp [hm]
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_const_nhds (x := ∫ ξ : E, ‖(𝓕 u) ξ‖ ^ 2) |>.sub hi).sqrt
  simp only [sub_self, Real.sqrt_zero] at ht
  exact ht.congr fun s => by rw [← h s, Real.sqrt_sq (norm_nonneg _)]

/-- The projections commute with Bessel potentials, so their series also
converges after applying any subcritical Sobolev weight. -/
theorem sum_bands_sobolev {γ s : ℝ} {u : L²} (hu : MemLogarithmicEndpoint γ u)
    (hs : s < 1 - γ / 2) :
    ∃ v : L², besselPotential E ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v ∧
      (∀ l, besselPotential E ℂ s (Lp.toTemperedDistribution (band u l)) =
        Lp.toTemperedDistribution (band v l)) ∧ HasSum (band v) v := by
  obtain ⟨v, hv⟩ := hu.exists_besselPotential_of_lt hs
  refine ⟨v, hv, fun l => ?_, sum_bands v⟩
  apply (Fractional.besselPotential_eq_lp_iff_ae_fourier _ _ _).mpr
  filter_upwards [fourier_band v l, fourier_band u l,
    (Fractional.besselPotential_eq_lp_iff_ae_fourier s u v).mp hv] with ξ h₁ h₂ h₃
  by_cases hx : ξ ∈ shell l <;> simp [h₁, h₂, hx, h₃]

end

end SpontaneousStochasticity.Deductions.Commutator
