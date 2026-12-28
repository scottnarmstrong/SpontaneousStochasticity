module

public import SpontaneousStochasticity.Deductions.Mass.Cutoff
public import SpontaneousStochasticity.Deductions.Mass.Multiplier
public import SpontaneousStochasticity.Statements.Defs.Yaglom.IsCurrentPair
import SpontaneousStochasticity.Endpoint.DerivativeBesselMap
import SpontaneousStochasticity.Endpoint.PositiveMultiplier
import SpontaneousStochasticity.Yaglom.Current.Pairing
import SpontaneousStochasticity.Domain.FluxUniqueness

/-! # The fractional pairing with the expanding boundary test -/

public section

namespace SpontaneousStochasticity.Deductions.Mass

open Filter Homogenization TopologicalSpace Set Yaglom CurrentResults MeasureTheory
  TemperedDistribution LineDeriv MarkovProcess
open scoped Distributions ENNReal ComplexInnerProductSpace Topology SchwartzMap

variable {d : ℕ}
local notation "Eu" => EVec d
local notation "L²" => Lp ℂ 2 (volume : Measure Eu)
local notation "Test" => 𝓓((⊤ : Opens (Vec d)), ℝ)

noncomputable section

private theorem window_derivative_zero (chi : Test) {x : Vec d}
    (hx : x ∉ tsupport (⇑chi)) (i : Fin d) :
    fderiv ℝ (⇑chi) x (basisVec i) = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ (⇑chi) y (basisVec i))
    (fun h => hx ((tsupport_fderiv_apply_subset ℝ (basisVec i)) h))

private theorem sum_bessel (q : ℝ) (g b : Fin d → L²)
    (h : ∀ i, besselPotential Eu ℂ q (Lp.toTemperedDistribution (g i)) =
      Lp.toTemperedDistribution (b i)) :
    besselPotential Eu ℂ q (Lp.toTemperedDistribution (∑ i, g i)) =
      Lp.toTemperedDistribution (∑ i, b i) := by
  change ∀ i, besselPotential Eu ℂ q (Lp.toTemperedDistributionCLM ℂ volume 2 (g i)) =
    Lp.toTemperedDistributionCLM ℂ volume 2 (b i) at h
  change besselPotential Eu ℂ q (Lp.toTemperedDistributionCLM ℂ volume 2 (∑ i, g i)) =
    Lp.toTemperedDistributionCLM ℂ volume 2 (∑ i, b i)
  simp only [map_sum, h]

private theorem boundary_sum_ae (k : Vec d → Mat d) (u : Vec d → ℝ) (chi zeta : Test)
    (hzeta : tsupport (⇑chi) ⊆ interior {x | zeta x = 1})
    (p : L²) (hp : ∀ᵐ x ∂volume, p x = Complex.ofReal (zeta (WithLp.ofLp x) * u (WithLp.ofLp x)))
    (i : Fin d) (g : Fin d → L²)
    (hg : ∀ j, ∀ᵐ x ∂volume, g j x =
      (fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec j) * k (WithLp.ofLp x) j i) • p x) :
    ∀ᵐ x ∂volume, (∑ j, g j) x = ∑ j, Complex.ofReal (k (WithLp.ofLp x) j i) *
      Complex.ofReal (windowGrad chi u (WithLp.ofLp x) j) := by
  have he (j : Fin d) (x : Vec d) :
      zeta x * fderiv ℝ (⇑chi) x (basisVec j) = fderiv ℝ (⇑chi) x (basisVec j) := by
    by_cases hx : x ∈ tsupport (⇑chi)
    · rw [show zeta x = 1 from interior_subset (s := {x | zeta x = 1}) (hzeta hx), one_mul]
    · rw [window_derivative_zero chi hx j, mul_zero]
  filter_upwards [ae_all_iff.mpr hg, hp, Lp.coeFn_fun_finsetSum
      (s := Finset.univ) (f := g)] with x hx hpx hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hx j, hpx, Complex.real_smul]
  change Complex.ofReal (fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec j) *
      k (WithLp.ofLp x) j i) * Complex.ofReal (zeta (WithLp.ofLp x) * u (WithLp.ofLp x)) =
    Complex.ofReal (k (WithLp.ofLp x) j i) *
      Complex.ofReal (u (WithLp.ofLp x) * fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec j))
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  calc
    _ = (zeta (WithLp.ofLp x) * fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec j)) *
        (k (WithLp.ofLp x) j i * u (WithLp.ofLp x)) := by ring
    _ = _ := by rw [he]; ring

private theorem boundary_inner_bound (T : Fin d → L² →L[ℂ] L²)
    (V : L²) (b : Fin d → Fin d → L²) (N P C M : ℝ)
    (hN : 0 ≤ N) (hV : ‖V‖ ≤ N)
    (hb : ∀ i j, ‖b i j‖ ≤ C * M * P) :
    ‖∑ i, inner ℂ (T i V) (∑ j, b i j)‖ ≤
      ((∑ i, ‖T i‖) * (d : ℝ) * C) * M * N * P := by
  calc
    _ ≤ ∑ i, ‖inner ℂ (T i V) (∑ j, b i j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (‖T i‖ * N) * ((d : ℝ) * (C * M * P)) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · exact ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
      · calc
          ‖∑ j, b i j‖ ≤ ∑ j, ‖b i j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin d, C * M * P := Finset.sum_le_sum fun j _ => hb i j
          _ = _ := by simp
    _ = (∑ i, ‖T i‖) * N * ((d : ℝ) * (C * M * P)) := by simp only [Finset.sum_mul]
    _ = _ := by ring

/-- At opposite orders the current pairing is bounded by the two Bessel
norms and the Hölder bound of the stream times the window derivative. -/
theorem boundary_pairing_bound {gamma q beta : ℝ} (hq0 : gamma / 2 < q) (hqg : q < gamma)
    (k : Vec d → Mat d) (u : WholeL2 d) (chi zeta : Test)
    (hzeta : tsupport (⇑chi) ⊆ interior {x | zeta x = 1})
    (M N P : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (_hP : 0 ≤ P)
    (hreg : HasSobolevNormLE (1 - q) (fun x => zeta x * u x) N)
    (hreg' : HasSobolevNormLE q (fun x => zeta x * u x) P)
    (hbound : ∀ (x : Eu) i j,
      ‖fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec j) * k (WithLp.ofLp x) j i‖ ≤ M)
    (hholder : ∀ (x y : Eu) i j,
      ‖fderiv ℝ (⇑chi) (WithLp.ofLp y) (basisVec j) * k (WithLp.ofLp y) j i -
        fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec j) * k (WithLp.ofLp x) j i‖ ≤
        M * ‖y - x‖ ^ beta)
    (C : ℝ) (hC : 0 ≤ C)
    (hmul : ∀ (b : Eu → ℝ) (M' : ℝ), 0 ≤ M' →
      (∀ x, ‖b x‖ ≤ M') → (∀ x y, ‖b y - b x‖ ≤ M' * ‖y - x‖ ^ beta) →
      ∀ (u v : L²), besselPotential Eu ℂ q (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v →
      ∃ w z : L², (∀ᵐ x ∂volume, w x = b x • u x) ∧
        besselPotential Eu ℂ q (Lp.toTemperedDistribution w) = Lp.toTemperedDistribution z ∧
        ‖z‖ ≤ C * M' * ‖v‖)
    (T : Fin d → L² →L[ℂ] L²)
    (hT : ∀ i (p : L²) (D : 𝓢'(Eu, ℂ)),
      besselPotential Eu ℂ (1 - q) D = Lp.toTemperedDistribution p →
      besselPotential Eu ℂ (-q) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) D) =
        Lp.toTemperedDistribution (T i p))
    (a : ℝ) (ha : IsCurrentPair (G := ⊤) gamma k u (tsupport (⇑chi)) (windowGrad chi (⇑u)) a) :
    |a| ≤ ((∑ i, ‖T i‖) * (d : ℝ) * C) * M * N * P := by
  obtain ⟨w, V, hw, hV, hVN⟩ := hreg
  obtain ⟨p, Q, hp, hQ, hQP⟩ := hreg'
  let A (i j : Fin d) (x : Eu) :=
    fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec j) * k (WithLp.ofLp x) j i
  choose g b hg hb' hnorm using fun i j =>
    hmul (A i j) M hM (fun x => hbound x i j) (fun x y => hholder x y i j) p Q hQ
  let D (i : Fin d) := T i V
  let U (i : Fin d) := ∑ j, g i j
  let B (i : Fin d) := ∑ j, b i j
  let value := ∑ i, inner ℂ (D i) (B i)
  have hpair : domainFluxPairing q k u zeta
      (fun x i => Complex.ofReal (windowGrad chi (⇑u) (WithLp.ofLp x) i)) value := by
    refine ⟨w, D, U, B, hw, fun i => ⟨hT i V _ hV, ?_, ?_⟩, rfl⟩
    · exact boundary_sum_ae k u chi zeta hzeta p hp i (g i) (hg i)
    · exact sum_bessel q (g i) (b i) (hb' i)
  have ha' : IsCurrentPair (G := ⊤) gamma k u (tsupport (⇑chi)) (windowGrad chi (⇑u)) value.re := by
    refine ⟨q, zeta, hq0, hqg, hzeta, ?_, value, hpair, rfl⟩
    intro x hx
    funext j
    simp only [windowGrad, window_derivative_zero chi hx j, mul_zero, Pi.zero_apply]
  rw [Yaglom.isCurrentPair_unique_proof (G := ⊤) gamma k u _ chi.hasCompactSupport _ a _ ha ha']
  refine (Complex.abs_re_le_norm value).trans ?_
  exact boundary_inner_bound T V b N P C M hN hVN
    (fun i j => (hnorm i j).trans (mul_le_mul_of_nonneg_left hQP (mul_nonneg hC hM)))

/-- For expanding windows the boundary pairing is bounded by a constant
times the inverse square root of the radius times the two cutoff norms. -/
theorem expanding_pairing_bound {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (k : Vec d → Mat d) (Z : ℝ) (hZ : 0 ≤ Z)
    (hgrowth : ∀ (x : Eu) i j, ‖k (WithLp.ofLp x) j i‖ ≤ Z * Real.sqrt (1 + ‖x‖))
    (hinc : ∀ T : ℝ, 1 ≤ T → ∀ (x y : Eu) i j, ‖x‖ < T → ‖y‖ < T →
      0 < ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 →
      ‖k (WithLp.ofLp x) j i - k (WithLp.ofLp y) j i‖ ≤ Z * Real.sqrt (Real.log (2 + T)) *
        ‖x - y‖ ^ gamma * Real.sqrt (Real.log (1 / ‖x - y‖)))
    {L : Vec d → PathLaw d} (hcut : CutoffBounds gamma L)
    (u v : WholeL2 d) (hu : HasPathGeneratorValue L ⊤ u v) (chi : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : PosReal), 1 ≤ R.1 →
      ∀ a : ℝ, IsCurrentPair (G := ⊤) gamma k u (tsupport (⇑(dilatedWindow chi R)))
        (windowGrad (dilatedWindow chi R) (⇑u)) a →
      |a| ≤ C * R.1 ^ (-(1 / 4) : ℝ) * ‖u - v‖ ^ 2 := by
  let q := 3 * gamma / 4
  let beta := 7 * gamma / 8
  have hq0 : gamma / 2 < q := by dsimp [q]; linarith [hg.1]
  have hqg : q < gamma := by dsimp [q]; linarith [hg.1]
  have hq : 0 < q := (half_pos hg.1).trans hq0
  have hb : q < beta := by dsimp [q, beta]; linarith [hg.1]
  have hbg : beta < gamma := by dsimp [beta]; linarith [hg.1]
  have hb1 : beta ≤ 1 := by dsimp [beta]; linarith [hg.2]
  obtain ⟨zeta, hzeta⟩ := Domain.domain_exists_supported_cutoff ⊤ chi.hasCompactSupport chi.tsupport_subset
  obtain ⟨N, hN, hNreg⟩ := expanding_cutoff_sobolev hcut u v hu zeta (1 - q) (by linarith)
  obtain ⟨P, hP, hPreg⟩ := expanding_cutoff_sobolev hcut u v hu zeta q (by dsimp [q]; linarith [hg.2])
  obtain ⟨C, hC, hmul⟩ := Endpoint.exists_positive_bessel_multiplier (E := Eu) hq hb hb1
  choose T hT using fun i : Fin d => Endpoint.exists_bessel_derivative_clm (E := Eu) (1 - q)
    (EuclideanSpace.single (𝕜 := ℝ) i 1)
  have hT' i (p : L²) (D : 𝓢'(Eu, ℂ))
      (h : besselPotential Eu ℂ (1 - q) D = Lp.toTemperedDistribution p) :
      besselPotential Eu ℂ (-q) (lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) i 1) D) =
        Lp.toTemperedDistribution (T i p) := by
    have he : 1 - q - 1 = -q := by ring
    simpa only [he, Lp.toTemperedDistributionCLM_apply] using hT i p D h
  choose M rho hM hrho hbound hlip hsupp using cutoff_derivative_bounds chi
  have hex (i j : Fin d) := scaled_product_holder (hq.trans hb) hbg hb1
    (fun x => k (WithLp.ofLp x) j i) Z hZ (fun x => hgrowth x i j)
    (fun T hT x y => hinc T hT x y i j)
    (fun x => fderiv ℝ (⇑chi) (WithLp.ofLp x) (basisVec j))
    (M j) (rho j) (hM j) (hrho j) (hbound j) (hlip j) (hsupp j)
  choose A hA hest using hex
  let B := ∑ i, ∑ j, A i j
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
  have hAB i j : A i j ≤ B :=
    (Finset.single_le_sum (fun l _ => hA i l) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => hA l m) (Finset.mem_univ i))
  let D := (∑ i, ‖T i‖) * (d : ℝ) * C
  have hD : 0 ≤ D := by positivity
  refine ⟨D * B * N * P, by positivity, fun R hR a ha => ?_⟩
  let r := R.1
  let m := B * (r⁻¹ * Real.sqrt r)
  let n := N * r ^ (1 / 8 : ℝ) * ‖u - v‖
  let p := P * r ^ (1 / 8 : ℝ) * ‖u - v‖
  have hm : 0 ≤ m := by positivity
  have hn : 0 ≤ n := by positivity
  have hp : 0 ≤ p := by positivity
  have hbound' (x : Eu) (i j : Fin d) :
      ‖fderiv ℝ (⇑(dilatedWindow chi R)) (WithLp.ofLp x) (basisVec j) *
          k (WithLp.ofLp x) j i‖ ≤ m := by
    rw [dilated_derivative]
    exact ((hest i j R hR).1 x).trans
      (mul_le_mul_of_nonneg_right (hAB i j) (by positivity))
  have hholder' (x y : Eu) (i j : Fin d) :
      ‖fderiv ℝ (⇑(dilatedWindow chi R)) (WithLp.ofLp y) (basisVec j) *
          k (WithLp.ofLp y) j i -
        fderiv ℝ (⇑(dilatedWindow chi R)) (WithLp.ofLp x) (basisVec j) *
          k (WithLp.ofLp x) j i‖ ≤ m * ‖y - x‖ ^ beta := by
    rw [dilated_derivative, dilated_derivative]
    exact ((hest i j R hR).2 x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAB i j) (by positivity)) (by positivity))
  have h := boundary_pairing_bound hq0 hqg k u (dilatedWindow chi R)
    (dilatedWindow zeta R) (dilated_buffer chi zeta hzeta R) m n p hm hn hp
    (hNreg R hR) (hPreg R hR) hbound' hholder' C hC hmul T hT' a ha
  change |a| ≤ D * m * n * p at h
  refine h.trans_eq ?_
  dsimp only [m, n, p]
  have hr : 0 < r := R.2
  have he : r⁻¹ * Real.sqrt r * r ^ (1 / 8 : ℝ) * r ^ (1 / 8 : ℝ) =
      r ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    norm_num
  change _ = D * B * N * P * r ^ (-(1 / 4) : ℝ) * ‖u - v‖ ^ 2
  rw [← he]
  ring

end

end SpontaneousStochasticity.Deductions.Mass
