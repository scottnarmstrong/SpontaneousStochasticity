module

public import SpontaneousStochasticity.Deductions.Intervals.Event
import SpontaneousStochasticity.Deductions.Intervals.Step
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.PathResults.Interfaces.FixedTime
import SpontaneousStochasticity.Sharp.Dyadic.Restart
import SpontaneousStochasticity.Sharp.Dyadic.Gaussian
import SpontaneousStochasticity.Sharp.Dyadic.Telescope

/-! # Summing the dyadic interval comparisons at a deterministic time -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Sharp.Dyadic Gauss PathResults
open scoped ENNReal NNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ} {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1/32} {hd : 2 ≤ d}

private theorem average {L : Vec d → PathLaw d} {P : SubMarkovKernelSemigroup (Vec d)}
    (hm : IsStrongMarkovPathFamily L P) {t s h v e b : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hh : 0 ≤ h) (hv : 0 ≤ v) {Q : Set (Vec d)} (hQ : IsOpen Q)
    (hex : (L 0).toMeasure.real (survival Q t)ᶜ ≤ b)
    {f : Vec d → ℝ} (hf : Measurable f) (hf' : ∀ x, |f x| ≤ 1) (he : 0 ≤ e)
    (hstep : ∀ x ∈ Q, |transition L h f x - heat v f x| ≤ e) :
    |transition L (s+h) f 0 - transition L s (heat v f) 0| ≤ e + 2*b := by
  rw [restart hm hf hf' hs hh]
  exact (prefix_error (transition_measurable hm hf h) (heat_measurable hf hv)
    (transition_bound hf' L h) (heat_bound hf' v) hQ hst he hstep).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hex (by norm_num : (0:ℝ) ≤ 2)))

private theorem half_time (i : ℕ) (R : ℝ) :
    (R * Real.sqrt (fraction (i+1))) ^ 2 + (R * Real.sqrt (fraction (i+1))) ^ 2 =
      (R * Real.sqrt (fraction i)) ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (fraction_pos _).le, Real.sq_sqrt (fraction_pos _).le,
    fraction_succ]
  ring

private theorem rate_sum {A D K γ p : ℝ} (_hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (hA : 1 ≤ A) (_hD : 0 < D) (_hK : 0 < K) (hp : 1 ≤ p)
    {J : ℕ} (hj : (J:ℝ) ≤ 2*gaussianLogScale γ) :
    let ℓ := gaussianLogScale γ
    let W := Sharp.Dyadic.weight γ (p+ℓ)
    9*d*A*Real.sqrt ℓ*Real.sqrt γ + Real.sqrt 2*Real.sqrt d*Real.sqrt γ +
      4*γ^4 + J*(8*γ^4) + 4*(K*D*W*ℓ) ≤
      (9*d*A + Real.sqrt 2*Real.sqrt d + 20 + 4*K*D) * (ℓ*W) := by
  intro ℓ W
  have hl : 1 ≤ ℓ := gaussianLogScale_ge_one γ
  have hℓ : 0 < ℓ := gaussianLogScale_pos γ
  have hW : Real.sqrt γ ≤ W := weight_lower hg.1 (le_add_of_nonneg_left (zero_le_one.trans hp))
  have hW' : 0 ≤ W := (Real.sqrt_nonneg _).trans hW
  have hsℓ : Real.sqrt ℓ ≤ ℓ := Real.sqrt_le_iff.mpr ⟨hℓ.le, by nlinarith⟩
  have h₁ : Real.sqrt ℓ*Real.sqrt γ ≤ ℓ*W := by gcongr
  have h₂ : Real.sqrt γ ≤ ℓ*W := hW.trans (le_mul_of_one_le_left hW' hl)
  have hγ4 : γ^4 ≤ Real.sqrt γ := by
    refine (pow_le_of_le_one hg.1.le (by linarith [hg.2]) (by decide : 4 ≠ 0)).trans ?_
    exact Real.le_sqrt_of_sq_le (by nlinarith [hg.1,hg.2])
  have h₃ : γ^4 ≤ W := hγ4.trans hW
  have h₄ : (J:ℝ)*(8*γ^4) ≤ 16*(ℓ*W) := by
    calc
      _ ≤ (2*ℓ)*(8*W) := by gcongr
      _ = _ := by ring
  have h₅ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 9*(d:ℝ)*A by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Real.sqrt 2*Real.sqrt d by positivity)
  have h₇ := mul_le_mul_of_nonneg_left (hγ4.trans h₂) (show (0:ℝ) ≤ 4 by norm_num)
  linarith only [h₄,h₅,h₆,h₇]

/-- Step 3 of Proposition 2.10. Uniform containment permits deterministic
restart at the specified time grid, with a geometrically summable smoothed
error and a short final unsmoothed interval. -/
theorem sum_intervals (point : pointwiseComparisonStmt) (images : dirichletHeatStmt)
    (laws : viscousLawsStmt) (d : ℕ) (hd : 2 ≤ d) (A D : ℝ) (hA : 1 ≤ A) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ) (ν : Ioi (0:ℝ))
      (t : ℝ≥0) (_ht : 0 < t) (R a p : ℝ), 0 < R → 0 < a → a*(t:ℝ) = R^2 → 1 ≤ p →
      ∀ J : ℕ, fraction J ≤ γ → (J:ℝ) ≤ 2*gaussianLogScale γ →
      (∀ i ≤ J, γ ≤ Real.sqrt (fraction i)) →
      (∀ i : Fin (J+1), ∀ k : Grid d γ,
        let n := scaleIndex γ A R i
        CubeControl hd hg j ν (gridCenter n k) ((3:ℝ)^n) a
          (remaining t i) (D * Sharp.Dyadic.weight γ (p+gaussianLogScale γ) *
            gaussianLogScale γ * (remaining t i : ℝ))) →
      ∀ g : Vec d →ᵇ ℝ, (∀ y, |g y| ≤ 1) →
      (∀ y w, |g y-g w| ≤ R⁻¹ * euclideanDist y w) →
      |transition (livePathLawFor hd hg j ν) t g 0 - heat (R^2) g 0| ≤
        B * gaussianError γ p := by
  obtain ⟨K,hK,hstep⟩ := one_interval point images d hd
  refine ⟨9*d*A+Real.sqrt 2*Real.sqrt d+20+4*K*D, by positivity, ?_⟩
  intro γ hg j ν t ht R a p hR ha he hp J hJ hJl hall hc g hb hgLip
  obtain ⟨P,hm,_⟩ := ((laws.2 d hd γ hg ν).2 j).2
  let L := livePathLawFor hd hg j ν
  let ℓ := gaussianLogScale γ
  let W := Sharp.Dyadic.weight γ (p+ℓ)
  let N := D*W*ℓ
  have hℓ := gaussianLogScale_pos γ
  have hW : 0 ≤ W := by unfold W Sharp.Dyadic.weight; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  let n (i : ℕ) := scaleIndex γ A R i
  let l (i : ℕ) := (3:ℝ)^n i
  let r (i : ℕ) := R*Real.sqrt (fraction i)
  let v (i : ℕ) := (r i)^2
  let h (i : ℕ) := (remaining t i : ℝ)
  let F (i : ℕ) := heat (v i) g
  let Q := openCube (0 : Vec d) (l 0 / 3)
  have hl (i : ℕ) : 0 < l i := by unfold l; positivity
  have hr (i : ℕ) : 0 < r i := mul_pos hR (Real.sqrt_pos.mpr (fraction_pos _))
  have hrl (i : ℕ) : r i ≤ l i := by
    have hh := (scale_bounds (γ := γ) hA hR i).1
    have h₁ : 1 ≤ Real.sqrt ℓ := Real.one_le_sqrt.mpr (gaussianLogScale_ge_one γ)
    have h₂ : 1 ≤ 9*A*Real.sqrt ℓ := by
      have h := mul_le_mul hA h₁ zero_le_one (show 0 ≤ A by linarith)
      nlinarith only [h]
    calc
      _ ≤ (9*A*Real.sqrt ℓ)*r i := le_mul_of_one_le_left (hr i).le h₂
      _ = 9*(A*Real.sqrt ℓ*r i) := by ring
      _ ≤ _ := hh
  have hh (i : ℕ) : 0 < h i := remaining_pos ht _
  have hh' (i : ℕ) : h i ≤ (t:ℝ) := by
    unfold h
    rw [remaining_coe]
    exact mul_le_of_le_one_left t.2 (pow_le_one₀ (by norm_num) (by norm_num))
  have hv (i : ℕ) : a*h i = v i := by
    unfold h v r
    rw [remaining_coe, mul_left_comm, he, mul_pow, Real.sq_sqrt (fraction_pos i).le, mul_comm]
  have hF (i : ℕ) : Measurable (F i) := heat_measurable g.continuous.measurable (sq_nonneg _)
  have hFb (i : ℕ) : ∀ y, |F i y| ≤ 1 := heat_bound hb _
  obtain ⟨k₀,hk₀⟩ := grid_zero d γ
  have hctrl0 := hc ⟨0,Nat.zero_lt_succ _⟩ k₀
  change CubeControl hd hg j ν (gridCenter (n 0) k₀) (l 0) a (remaining t 0) (N*h 0) at hctrl0
  rw [hk₀] at hctrl0
  have ht0 : remaining t 0 = t := by
    apply NNReal.eq
    rw [remaining_coe]
    simp [fraction]
  have hcontain : (L 0).toMeasure.real (survival Q t)ᶜ ≤ γ^4 := by
    have h := hctrl0.exit 0 (cube_center _ (by positivity : 0 < l 0/9))
    rw [ht0] at h
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hg.1.le _) h
  have hcover (i : ℕ) (hi : i ≤ J) (x : Vec d) (hx : x ∈ Q) :
      ∃ k : Grid d γ, x ∈ openCube (gridCenter (n i) k) (l i/9) := by
    have he₁ : (3:ℝ)^(n 0-1) = l 0/3 := by unfold l; rw [zpow_sub₀ (by norm_num), zpow_one]
    have he₂ : (3:ℝ)^(n i-2) = l i/9 := by unfold l; rw [zpow_sub₀ (by norm_num)]; norm_num
    change x ∈ openCube 0 (l 0/3) at hx
    rw [← he₁] at hx
    rw [← he₂]
    exact grid_cover hg.1 (by linarith [hg.2]) (scale_ratio hg.1 hA hR i (hall i hi)) x hx
  have hcmp (i : ℕ) (hi : i ≤ J) (x : Vec d) (hx : x ∈ Q) :
      |transition L (h i) (F i) x - heat (v i) (F i) x| ≤
        K*N*Real.sqrt (fraction i) + 6*γ^4 := by
    obtain ⟨k,hx'⟩ := hcover i hi x hx
    have hctrl := hc ⟨i,Nat.lt_succ_of_le hi⟩ k
    have h := hstep γ hg j ν _ (l i) a R (r i) N (remaining t i) (hr i) (hrl i)
      hR ha (remaining_pos ht _) (hv i) hN hctrl x hx' g hb hgLip
    have heq : r i/R = Real.sqrt (fraction i) := by unfold r; field_simp
    rwa [heq] at h
  let U (i : ℕ) := transition L ((t:ℝ)-h i) (F i) 0
  have hinc (i : ℕ) (hi : i < J) :
      |U (i+1)-U i| ≤ 8*γ^4 + (K*N)*(3/4:ℝ)^i := by
    have hdif : (t:ℝ)-h i+h (i+1) = (t:ℝ)-h (i+1) := by
      unfold h
      rw [remaining_coe, remaining_coe, fraction_succ]
      ring
    have hheat : heat (v (i+1)) (F (i+1)) = F i := by
      funext x
      unfold F v r
      rw [heat_double g.continuous.measurable hb (sq_nonneg _), half_time i R]
    have h := average hm (sub_nonneg.mpr (hh' i)) (sub_le_self _ (hh i).le)
      (hh (i+1)).le (sq_nonneg _) (cube_open 0 (by positivity : 0 < l 0/3))
      hcontain (hF (i+1)) (hFb (i+1)) (by positivity) (hcmp (i+1) hi)
    rw [hdif, hheat] at h
    have hgeom := mul_le_mul_of_nonneg_left (sqrt_fraction_succ i)
      (mul_nonneg hK.le hN)
    exact h.trans (by linarith only [hgeom])
  have hshort (x : Vec d) (hx : x ∈ Q) :
      |transition L (h J) g x - heat (v J) g x| ≤
        9*d*A*Real.sqrt ℓ*Real.sqrt γ + Real.sqrt 2*Real.sqrt d*Real.sqrt γ + 2*γ^4 := by
    obtain ⟨k,hx'⟩ := hcover J le_rfl x hx
    have hctrl := hc ⟨J,Nat.lt_succ_self _⟩ k
    have h := short_step hd (hl J) hR hctrl hx' g hb hgLip
    have hheat := smooth_error (by omega : 0 < d) hR (Real.sqrt_pos.mpr (fraction_pos J)) g hgLip x
    have hlen : (d:ℝ)*(l J/3)/R ≤ 9*d*A*Real.sqrt ℓ*Real.sqrt γ := by
      have hh := (scale_bounds (γ := γ) hA hR J).2.le
      have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ)
        (show 0 ≤ 27*A*Real.sqrt ℓ*R by positivity)
      apply (div_le_iff₀ hR).mpr
      have h₂ : l J ≤ 27*A*Real.sqrt ℓ*R*Real.sqrt γ := by
        calc
          _ ≤ 27*(A*Real.sqrt ℓ*(R*Real.sqrt (fraction J))) := hh
          _ = (27*A*Real.sqrt ℓ*R)*Real.sqrt (fraction J) := by ring
          _ ≤ _ := h₁
      calc
        _ = (d:ℝ)/3*l J := by ring
        _ ≤ ((d:ℝ)/3)*(27*A*Real.sqrt ℓ*R*Real.sqrt γ) := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = _ := by ring
    have hsm := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ)
      (show 0 ≤ Real.sqrt 2*Real.sqrt d by positivity)
    exact (abs_sub_le _ (g x) _).trans (by linarith only [h,hheat,hlen,hsm])
  have hlast := average hm (sub_nonneg.mpr (hh' J)) (sub_le_self _ (hh J).le)
    (hh J).le (sq_nonneg _) (cube_open 0 (by positivity : 0 < l 0/3)) hcontain
    g.continuous.measurable hb (by positivity) hshort
  rw [sub_add_cancel] at hlast
  have hlast' : |transition L t g 0 - U J| ≤
      9*d*A*Real.sqrt ℓ*Real.sqrt γ + Real.sqrt 2*Real.sqrt d*Real.sqrt γ + 4*γ^4 :=
    hlast.trans_eq (by ring)
  have hz : U 0 = heat (R^2) g 0 := by
    unfold U h
    rw [ht0, sub_self, transition_zero hm (hF 0)]
    simp [F, v, r, fraction]
  rw [← hz]
  have H := telescope U (8*γ^4) (K*N) _ _ (mul_nonneg hK.le hN) J hinc hlast'
  have H' := rate_sum hd hg hA hD hK hp hJl
  have heq : ℓ*W = gaussianError γ p := by
    unfold ℓ W Sharp.Dyadic.weight gaussianError
    rw [Real.sqrt_mul hg.1.le]
    ring
  rw [← heq]
  exact H.trans (by simpa only [N, mul_assoc] using H')

end

end SpontaneousStochasticity.Deductions.Intervals
