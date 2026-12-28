module

public import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
import SpontaneousStochasticity.Deductions.StrongTrials.Gradients
import SpontaneousStochasticity.Endpoint.NegativeMultiplier
import SpontaneousStochasticity.Endpoint.PositiveMultiplier
import SpontaneousStochasticity.Fractional.FrozenDuality
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Deductions.Current.Duality

/-! # Negative-order multiplication of zero-extended trial gradients -/

public section

namespace SpontaneousStochasticity.Deductions.StrongTrials

open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open CurrentOperatorLimit CurrentResults Endpoint Filter Homogenization LineDeriv MeasureTheory
open TemperedDistribution TopologicalSpace
open scoped ComplexInnerProductSpace Distributions ENNReal SchwartzMap Topology

variable {d : ℕ} {Q : Opens (Vec d)} {γ : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ
local notation "m" i => EuclideanSpace.single (𝕜 := ℝ) i 1

/-- Bessel representatives add over a finite family. -/
theorem bessel_fin_sum (s : ℝ) (f g : Fin d → L²)
    (h : ∀ j, B s (ι₂ (f j)) = ι₂ (g j)) :
    B s (ι₂ (∑ j, f j)) = ι₂ (∑ j, g j) := by
  simp only [map_sum, h]

private theorem positive_preimage {θ : ℝ} (hθ : 0 ≤ θ) (x : L²) :
    ∃ a : L², B θ (ι₂ a) = ι₂ x := by
  obtain ⟨a, ha, _⟩ := Domain.domain_lower_bessel_gradient
    (show -θ ≤ 0 by linarith) (show B 0 (ι₂ x) = ι₂ x by simp [besselPotential_zero])
  refine ⟨a, ?_⟩
  rw [← show B (-θ) (ι₂ x) = ι₂ a from ha, besselPotential_besselPotential_apply,
    neg_add_cancel, besselPotential_zero, ContinuousLinearMap.id_apply]

/-- On an L² gradient the negative-order multiplier agrees with pointwise
multiplication. The bound is measured on its Bessel representative. -/
theorem negative_product_bound {θ β : ℝ} (hθ : 0 < θ) (hθβ : θ < β) (hβ : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : E → ℝ) (M : ℝ), 0 ≤ M → Continuous b →
      (∀ x, ‖b x‖ ≤ M) → (∀ x y, ‖b y - b x‖ ≤ M * ‖y - x‖ ^ β) →
      ∀ (g v : L²), B (-θ) (ι₂ g) = ι₂ v →
        ∃ (w z : L²), (∀ᵐ x ∂volume, w x = b x • g x) ∧
          B (-θ) (ι₂ w) = ι₂ z ∧ ‖z‖ ≤ C * M * ‖v‖ := by
  obtain ⟨C, hC, hneg⟩ := exists_negative_bessel_multiplier («E» := E) hθ hθβ hβ
  obtain ⟨_, _, hpos⟩ := exists_positive_bessel_multiplier («E» := E) hθ hθβ hβ
  refine ⟨C, hC, fun b M hM hc hb hosc g v hv => ?_⟩
  obtain ⟨J, ⟨z, _, hnorm, hpair⟩, _⟩ := hneg b M hM hb hosc (ι₂ g) v hv
  have hw : MemLp (fun x => b x • g x) 2 volume := by
    apply (Lp.memLp g).of_le_mul (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    exact ae_of_all _ fun x => (norm_smul _ _).le.trans
      (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  let w := hw.toLp _
  obtain ⟨z', hz', _⟩ := Domain.domain_lower_bessel_gradient
    (show -θ ≤ 0 by linarith) (show B 0 (ι₂ w) = ι₂ w by simp [besselPotential_zero])
  change B (-θ) (ι₂ w) = ι₂ z' at hz'
  have he : z' = z := by
    apply ext_inner_right ℂ
    intro t
    obtain ⟨a, ha⟩ := positive_preimage hθ.le t
    obtain ⟨f, x, hf, hx, _⟩ := hpos b M hM hb hosc a t ha
    rw [hpair a t f x ha hf hx,
      ← Fractional.inner_eq_inner_opposite_besselPotential θ w a z' t hz' ha,
      ← Fractional.inner_eq_inner_opposite_besselPotential θ g f v x hv hx,
      L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hf] with y hy hy'
    rw [show w y = _ from hy, hy']
    simp only [RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring
  exact ⟨w, z, hw.coeFn_toLp, he ▸ hz', hnorm⟩

/-- The stream times a smooth compact cutoff has bounded Hölder components.
The cutoff and stream continuity also give continuity in Euclidean coordinates. -/
theorem localized_stream (hstream : Pairing.StreamBounds)
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ) {β : ℝ} (hβ : 0 < β) (hβg : β < γ)
    (χ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    let b (i j : Fin d) (x : E) := χ (WithLp.ofLp x) * anchoredStream hg k (WithLp.ofLp x) i j
    ∃ M : ℝ, 0 ≤ M ∧ (∀ i j, Continuous (b i j)) ∧ (∀ x i j, ‖b i j x‖ ≤ M) ∧
      ∀ x y i j, ‖b i j y - b i j x‖ ≤ M * ‖y - x‖ ^ β := by
  intro b
  obtain ⟨M, hM, hb, hosc⟩ := Pairing.holder hstream hg k hβ hβg χ
  refine ⟨M, hM, fun i j => ?_, hb, hosc⟩
  exact (χ.contDiff.continuous.comp (PiLp.continuous_ofLp 2 _)).mul
    (((Pairing.streamContinuous hstream hg k).matrix_elem i j).comp (PiLp.continuous_ofLp 2 _))

private theorem eventual_bessel_gradient_difference {t : ℝ}
    (p : ℕ → DirichletTrial Q) (g : ℕ → Fin d → L²)
    (hg : ∀ n j, lineDerivOp (m j)
      (ι₂ (oplimitZeroExtendL2 Q.isOpen.measurableSet (potential (p n)))) = ι₂ (g n j))
    {V : ℕ → L²}
    (hV : ∀ᶠ n in atTop, B t (ι₂ (oplimitZeroExtendL2 Q.isOpen.measurableSet
      (potential (p n)))) = ι₂ (V n)) :
    ∃ T : Fin d → L² →L[ℂ] L²,
      ∀ᶠ n in atTop, ∀ᶠ n' in atTop, ∀ j,
        B (t - 1) (ι₂ (g n j - g n' j)) = ι₂ (T j (V n - V n')) := by
  obtain ⟨T, hT⟩ := trial_derivative_maps (d := d) t
  refine ⟨T, ?_⟩
  filter_upwards [hV] with n hn
  filter_upwards [hV] with n' hn' j
  have h₁ := hT j _ _ hn
  have h₂ := hT j _ _ hn'
  rw [hg] at h₁ h₂
  rw [map_sub, map_sub, h₁, h₂, map_sub, map_sub]

/-- Stream products of the zero-extended gradients are Cauchy at any
target order below a subcritical order where Hölder multiplication acts. -/
theorem stream_product_cauchy (hstream : Pairing.StreamBounds)
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (hb : Bornology.IsBounded (Q : Set (Vec d))) (p : ℕ → DirichletTrial Q)
    {s t : ℝ} (hst : s ≤ t) (ht : 1 - γ < t) (ht' : t < 1)
    {V : ℕ → L²} {v : L²}
    (hV : ∀ᶠ n in atTop, B t (ι₂ (oplimitZeroExtendL2 Q.isOpen.measurableSet
      (potential (p n)))) = ι₂ (V n)) (hlim : Tendsto V atTop (𝓝 v))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : Fin d, ∀ᶠ n' in atTop, HasSobolevNormLE (s - 1)
      ((Q : Set (Vec d)).indicator (fun x => matVecMul (anchoredStream hg k x)
        ((p n).1.toH1Function.grad x - (p n').1.toH1Function.grad x) i)) ε := by
  let β := (1 - t + γ) / 2
  have hθ : 0 < 1 - t := sub_pos.mpr ht'
  have hθβ : 1 - t < β := by dsimp [β]; linarith
  have hβg : β < γ := by dsimp [β]; linarith
  obtain ⟨χ, _, hχ, hχc, hχQ, _, _⟩ := Current.cutoff hb (1 - t)
  let χ₀ : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨χ, hχ, hχc, Set.subset_univ _⟩
  obtain ⟨M, hM, hcont, hbound, hosc⟩ := localized_stream hstream hg k (hθ.trans hθβ) hβg χ₀
  obtain ⟨C, hC, hmul⟩ := negative_product_bound (d := d) hθ hθβ
    (show β ≤ 1 by linarith only [hβg, hg.2])
  choose g hgrepr hgder using fun n j => trial_gradient_extension hb (p n) j
  obtain ⟨T, hT⟩ := eventual_bessel_gradient_difference p g hgder hV
  let A := ∑ j : Fin d, C * M * ‖T j‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hδ : 0 < ε / (2 * (A + 1)) := by positivity
  have hnear := (Metric.tendsto_nhds.1 hlim) _ hδ
  filter_upwards [hnear, hT] with n hnv hn i
  filter_upwards [hnear, hn] with n' hn' hdiff
  have hsmall : A * ‖V n - V n'‖ ≤ ε := by
    have hh : ‖V n - V n'‖ ≤ ε / (A + 1) := by
      rw [← dist_eq_norm]
      refine (dist_triangle_right _ _ v).trans ?_
      apply le_of_lt
      convert add_lt_add hnv hn' using 1
      field_simp
      norm_num
    calc
      _ ≤ (A + 1) * ‖V n - V n'‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ ≤ (A + 1) * (ε / (A + 1)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ε := by field_simp
  have hq : -(1 - t) = t - 1 := by ring
  choose f z hf hz hzC using fun j => hmul _ M hM (hcont i j)
    (fun x => hbound x i j) (fun x y => hosc x y i j)
    (g n j - g n' j) (T j (V n - V n')) (hq.symm ▸ hdiff j)
  let fsum : L² := ∑ j, f j
  let zsum : L² := ∑ j, z j
  have hsum : B (t - 1) (ι₂ fsum) = ι₂ zsum := by
    rw [← hq]
    exact bessel_fin_sum _ f z hz
  obtain ⟨a, ha, haZ⟩ := Domain.domain_lower_bessel_gradient (sub_le_sub_right hst 1) hsum
  refine ⟨fsum, a, ?_, ha, haZ.trans ?_⟩
  · have hreps := ae_all_iff.2 (fun j => (hf j).and
      ((Lp.coeFn_sub (g n j) (g n' j)).and ((hgrepr n j).and (hgrepr n' j))))
    filter_upwards [Lp.coeFn_fun_finsetSum (s := Finset.univ) (f := f), hreps] with x hx h
    change fsum x = _
    rw [show fsum x = ∑ j, f j x from hx]
    by_cases hQ : WithLp.ofLp x ∈ (Q : Set (Vec d))
    · rw [Set.indicator_of_mem hQ]
      change _ = Complex.ofReal (∑ j, anchoredStream hg k (WithLp.ofLp x) i j *
        ((p n).1.toH1Function.grad (WithLp.ofLp x) j -
          (p n').1.toH1Function.grad (WithLp.ofLp x) j))
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h j
      rw [h₁, h₂, Pi.sub_apply, h₃, h₄, Set.indicator_of_mem hQ, Set.indicator_of_mem hQ]
      change (χ (WithLp.ofLp x) * _) • _ = _
      rw [hχQ _ hQ, one_mul, ← Complex.ofReal_sub, Complex.real_smul, ← Complex.ofReal_mul]
    · rw [Set.indicator_of_notMem hQ, Complex.ofReal_zero]
      apply Finset.sum_eq_zero
      intro j _
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h j
      rw [h₁, h₂, Pi.sub_apply, h₃, h₄, Set.indicator_of_notMem hQ, Set.indicator_of_notMem hQ,
        sub_self, smul_zero]
  · calc
      ‖zsum‖ ≤ ∑ j, ‖z j‖ := norm_sum_le _ _
      _ ≤ ∑ j, C * M * (‖T j‖ * ‖V n - V n'‖) := Finset.sum_le_sum fun j _ =>
        (hzC j).trans (mul_le_mul_of_nonneg_left ((T j).le_opNorm _) (by positivity))
      _ = A * ‖V n - V n'‖ := by simp only [A, Finset.sum_mul, mul_assoc]
      _ ≤ ε := hsmall

end SpontaneousStochasticity.Deductions.StrongTrials
