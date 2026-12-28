module

public import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
public import SpontaneousStochasticity.Deductions.Pairing.Multiplier
public import SpontaneousStochasticity.Statements.Defs.IsBoundedEnergyTrialSequence
public import SpontaneousStochasticity.Statements.Defs.IsCurrentLimit
public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
import SpontaneousStochasticity.Deductions.StrongTrials.Gradients
import SpontaneousStochasticity.Deductions.StrongTrials.Products
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Deductions.Current.Pairings
import SpontaneousStochasticity.Endpoint.PositiveMultiplier
import SpontaneousStochasticity.Fractional.FrozenDuality

/-! # Identification of the strong trial limit by the Sobolev pairing -/

public section

namespace SpontaneousStochasticity.Deductions.StrongTrials

open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open CurrentOperatorLimit CurrentResults Endpoint Filter Homogenization Interfaces.Domain LineDeriv
open MeasureTheory TemperedDistribution TopologicalSpace Yaglom
open scoped ComplexInnerProductSpace Distributions ENNReal SchwartzMap Topology

variable {d : ℕ} {Q : Opens (Vec d)} {γ : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ
local notation "m" i => EuclideanSpace.single (𝕜 := ℝ) i 1

private theorem test_representative (θ : ℝ) (ψ : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ (a A : L²), (∀ᵐ x ∂volume, a x = Complex.ofReal (ψ (WithLp.ofLp x))) ∧
      B θ (ι₂ a) = ι₂ A := by
  let e : E ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let f := ((ψ.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left
    (map_zero Complex.ofRealCLM)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (ψ.contDiff.comp e.contDiff))
  obtain ⟨A, hA⟩ := f.memSobolev (s := θ) (p := 2)
  refine ⟨f.toLp 2 volume, A, f.coeFn_toLp 2 volume, ?_⟩
  change B θ (Lp.toTemperedDistribution (f.toLp 2 volume)) = Lp.toTemperedDistribution A
  rwa [Lp.toTemperedDistribution_toLp_eq]

private theorem stream_test_representatives (hstream : Pairing.StreamBounds)
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ) {θ : ℝ} (hθ : 0 < θ) (hθg : θ < γ)
    (ψ : Fin d → 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    ∃ b c : Fin d → L², (∀ j, ∀ᵐ x ∂volume, b j x =
      Complex.ofReal (∑ i, anchoredStream hg k (WithLp.ofLp x) i j * ψ i (WithLp.ofLp x))) ∧
      ∀ j, B θ (ι₂ (b j)) = ι₂ (c j) := by
  let β := (θ + γ) / 2
  have hθβ : θ < β := by dsimp [β]; linarith
  have hβg : β < γ := by dsimp [β]; linarith
  let U := ⋃ i, tsupport (⇑(ψ i))
  have hU : Bornology.IsBounded U :=
    Bornology.isBounded_iUnion.2 (fun i => (ψ i).hasCompactSupport.isBounded)
  obtain ⟨r, hr⟩ := hU.subset_ball (0 : Vec d)
  let G : Opens (Vec d) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  obtain ⟨χ, _, hχ, hχc, hχG, _, _⟩ := Current.cutoff (Q := G) Metric.isBounded_ball θ
  let χ₀ : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨χ, hχ, hχc, Set.subset_univ _⟩
  obtain ⟨M, hM, _, hbound, hosc⟩ := localized_stream hstream hg k (hθ.trans hθβ) hβg χ₀
  obtain ⟨_, _, hmul⟩ := exists_positive_bessel_multiplier («E» := E) hθ hθβ
    (show β ≤ 1 by linarith only [hβg, hg.2])
  choose a A ha hA using fun i => test_representative θ (ψ i)
  choose f F hf hF _ using fun (i j : Fin d) =>
    hmul _ M hM (fun x => hbound x i j) (fun x y => hosc x y i j) (a i) (A i) (hA i)
  refine ⟨fun j => ∑ i, f i j, fun j => ∑ i, F i j, fun j => ?_,
    fun j => bessel_fin_sum θ (fun i => f i j) (fun i => F i j) (fun i => hF i j)⟩
  filter_upwards [Lp.coeFn_fun_finsetSum (s := Finset.univ) (f := fun i => f i j),
    ae_all_iff.2 (fun i => (hf i j).and (ha i))] with x hx h
  rw [hx, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(h i).1, (h i).2, Complex.real_smul, ← Complex.ofReal_mul]
  change Complex.ofReal ((χ (WithLp.ofLp x) * anchoredStream hg k (WithLp.ofLp x) i j) *
    ψ i (WithLp.ofLp x)) = _
  by_cases hn : ψ i (WithLp.ofLp x) = 0
  · rw [hn, mul_zero, mul_zero]
  · have hm : WithLp.ofLp x ∈ G := hr (Set.mem_iUnion.2 ⟨i, subset_tsupport _ hn⟩)
    rw [hχG _ hm, one_mul]

private theorem real_gradient_inner {g b : L²} {f test : Vec d → ℝ}
    (hQ : MeasurableSet (Q : Set (Vec d)))
    (hg : ∀ᵐ x ∂volume, g x = Complex.ofReal
      ((Q : Set (Vec d)).indicator f (WithLp.ofLp x)))
    (hb : ∀ᵐ x ∂volume, b x = Complex.ofReal (test (WithLp.ofLp x))) :
    ⟪g, b⟫ = Complex.ofReal (∫ x in (Q : Set (Vec d)), f x * test x) := by
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  rw [L2.inner_def, ← integral_indicator hQ, ← integral_complex_ofReal,
    ← he.integral_comp' (fun x => Complex.ofReal
      ((Q : Set (Vec d)).indicator (fun y => f y * test y) x))]
  apply integral_congr_ae
  filter_upwards [hg, hb] with x hx hy
  rw [RCLike.inner_apply, hx, hy, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  change _ = (Q : Set (Vec d)).indicator (fun y => f y * test y) (WithLp.ofLp x)
  by_cases h : WithLp.ofLp x ∈ (Q : Set (Vec d))
  · simp [h, mul_comm]
  · simp [h]

private theorem transpose_test_sum (hstream : Pairing.StreamBounds)
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (p : DirichletTrial Q) (ψ : Fin d → 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    (∑ j, ∫ x in (Q : Set (Vec d)), p.1.toH1Function.grad x j *
      ∑ i, anchoredStream hg k x i j * ψ i x) =
    ∑ i, ∫ x in (Q : Set (Vec d)), vecDot (p.1.toH1Function.grad x)
      (fun j => anchoredStream hg k x i j * ψ i x) := by
  let μ := volume.restrict (Q : Set (Vec d))
  let f (i j : Fin d) (x : Vec d) := p.1.toH1Function.grad x j *
    (anchoredStream hg k x i j * ψ i x)
  have hf (i j : Fin d) : Integrable (f i j) μ := by
    have hc := (((Pairing.streamContinuous hstream hg k).matrix_elem i j).mul
      (ψ i).contDiff.continuous)
    have hcs := (ψ i).hasCompactSupport.mul_left
      (f := fun x => anchoredStream hg k x i j)
    have hm : MemLp (fun x => anchoredStream hg k x i j * ψ i x) 2 μ :=
      hc.memLp_of_hasCompactSupport hcs
    exact (p.1.toH1Function.grad_memL2 j).integrable_mul hm
  have h₁ (j : Fin d) : (∫ x, p.1.toH1Function.grad x j *
      ∑ i, anchoredStream hg k x i j * ψ i x ∂μ) = ∑ i, ∫ x, f i j x ∂μ := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ (fun i _ => hf i j)
  have h₂ (i : Fin d) : (∫ x, vecDot (p.1.toH1Function.grad x)
      (fun j => anchoredStream hg k x i j * ψ i x) ∂μ) = ∑ j, ∫ x, f i j x ∂μ :=
    integral_finsetSum _ (fun j _ => hf i j)
  change (∑ j, ∫ x, p.1.toH1Function.grad x j * ∑ i, anchoredStream hg k x i j * ψ i x ∂μ) =
    ∑ i, ∫ x, vecDot (p.1.toH1Function.grad x) (fun j => anchoredStream hg k x i j * ψ i x) ∂μ
  simp_rw [h₁, h₂]
  exact Finset.sum_comm

/-- The current and the stream product have the same limit on compact vector
tests, and opposite Bessel orders give that limit as a Sobolev pairing. -/
theorem trial_current_pairing (hstream : Pairing.StreamBounds)
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ) (hb : Bornology.IsBounded (Q : Set (Vec d)))
    {u w : ScalarL2 (Q : Set (Vec d))} {ν : ℕ → PosReal} {p : ℕ → DirichletTrial Q}
    (ht : IsBoundedEnergyTrialSequence hg k u w ν p)
    {J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ)} (hJ : IsCurrentLimit p J)
    {s : ℝ} (hs : 1 - γ < s) (hs' : s < 1)
    {V : ℕ → L²} {v : L²}
    (hV : ∀ᶠ n in atTop, B s (ι₂ (oplimitZeroExtendL2 Q.isOpen.measurableSet
      (potential (p n)))) = ι₂ (V n))
    (hv : B s (ι₂ (oplimitZeroExtendL2 Q.isOpen.measurableSet u)) = ι₂ v)
    (hlim : Tendsto V atTop (𝓝 v)) (ψ : Fin d → 𝓓((⊤ : Opens (Vec d)), ℝ)) :
    hasDomainFluxPairing (1 - s) (anchoredStream hg k) ((Q : Set (Vec d)).indicator (⇑u))
      (fun _ => 1) (fun x i => Complex.ofReal (ψ i (WithLp.ofLp x)))
      (Complex.ofReal (∑ i, J i (ψ i))) := by
  let hQ := Q.isOpen.measurableSet
  let W := oplimitZeroExtendL2 hQ u
  have hθ : 0 < 1 - s := sub_pos.mpr hs'
  have hθg : 1 - s < γ := by linarith
  have hq : -(1 - s) = s - 1 := by ring
  obtain ⟨T, hT⟩ := trial_derivative_maps (d := d) s
  obtain ⟨b, c, hbtest, hctest⟩ := stream_test_representatives hstream hg k hθ hθg ψ
  choose g hgrepr hgder using fun n j => trial_gradient_extension hb (p n) j
  have hlimD : Tendsto (fun n => ∑ j, ⟪T j (V n), c j⟫) atTop (𝓝 (∑ j, ⟪T j v, c j⟫)) :=
    tendsto_finsetSum _ fun j _ => (((T j).continuous.tendsto _).comp hlim).inner tendsto_const_nhds
  have hres := Current.current_trial_residual_tendsto_zero hg k ν ht.1 p ht.2.1
    (fun n => le_iSup (fun n => currentEnergy hg k (ν n) (p n).1.toH1Function (p n).2) n)
  have hphys (i : Fin d) : Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
      vecDot ((p n).1.toH1Function.grad x) (fun j => anchoredStream hg k x i j * ψ i x))
      atTop (𝓝 (J i (ψ i))) := by
    have h := (hJ i (ψ i)).sub
      (SpontaneousStochasticity.Current.current_residual_pairing_tendsto_zero hg k p hres i (ψ i))
    rw [sub_zero] at h
    exact h.congr fun n => by dsimp only; ring
  have hmatch : ∀ᶠ n in atTop, (∑ j, ⟪T j (V n), c j⟫) =
      Complex.ofReal (∑ i, ∫ x in (Q : Set (Vec d)),
        vecDot ((p n).1.toH1Function.grad x) (fun j => anchoredStream hg k x i j * ψ i x)) := by
    filter_upwards [hV] with n hn
    rw [← transpose_test_sum hstream hg k (p n) ψ, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hd := hT j _ _ hn
    rw [hgder, ← hq] at hd
    rw [← Fractional.inner_eq_inner_opposite_besselPotential (1 - s) _ _ _ _ hd (hctest j)]
    exact real_gradient_inner hQ (hgrepr n j) (hbtest j)
  have hlimJ := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_finsetSum Finset.univ (fun i _ => hphys i))
  refine ⟨W, (fun j => T j v), b, c, ?_, fun j => ⟨?_, ?_, hctest j⟩,
    tendsto_nhds_unique hlimJ (hlimD.congr' hmatch)⟩
  · simpa only [one_mul, W, zeroExtend] using oplimitZeroExtendL2_ae hQ u
  · rw [hq]
    exact hT j _ _ hv
  · simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using hbtest j

end SpontaneousStochasticity.Deductions.StrongTrials
