module

public import SpontaneousStochasticity.PathResults.GreenVariation.Real
public import SpontaneousStochasticity.Sharp.Elliptic.Parameters
import SpontaneousStochasticity.PathResults.GreenVariation.Event
import SpontaneousStochasticity.PathResults.GreenVariation.Scales
import SpontaneousStochasticity.Sharp.Elliptic.ShellBounds

/-! # Simultaneous estimates at the terminal diffusive scale -/

public section

namespace SpontaneousStochasticity.PathResults.GreenVariation

open Homogenization MeasureTheory Set Gauss Viscous Sharp Sharp.Elliptic
open scoped ENNReal NNReal

variable {d : ℕ} {γ c A : ℝ}

private theorem small_error {K l : ℝ} (hγ : 0 < γ) (hK : 0 < K)
    (hl : 1 ≤ l) (hl' : l < 3 * gaussianLogScale γ)
    (hsmall : 9 * K * eta γ * gaussianLogScale γ ^ 2 ≤ 1) :
    K * eta γ * l^2 ≤ 1 ∧ K * eta γ ≤ 1 := by
  have hη := eta_pos hγ
  have hl₀ := zero_lt_one.trans_le hl
  have h : K * eta γ * l^2 ≤ 1 := by
    calc
      _ ≤ K * eta γ * (3 * gaussianLogScale γ)^2 := by gcongr
      _ = 9 * K * eta γ * gaussianLogScale γ ^ 2 := by ring
      _ ≤ 1 := hsmall
  exact ⟨h, (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans h⟩

/-- On one event all bounds needed for the real and complex Green
pairings hold for every regular pair and every normalized test. -/
theorem good_samples (hgreen : greenCubeStmt) (d : ℕ) (hd : 2 ≤ d) (c : ℝ)
    (hc : 0 < c) (A : ℝ) (hA : 1 ≤ A) :
    ∃ (g : Ioc (0 : ℝ) (1/32)) (R T K : ℝ), 0 < R ∧ 0 ≤ T ∧ 0 < K ∧
    ∀ (γ : ℝ) (hg : 0 < γ ∧ γ ≤ 1/32), γ ≤ g.1 →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ c P)
      (t : ℝ≥0), 0 < t →
      let r := inviscidSpreadingLength hg hc t
      Interfaces.Gauss.isGaussianTimeScale r 0 →
      let a := r^2 / (t : ℝ)
      ∀ ν : Ioi (0 : ℝ), ν.1 ≤ 1 → ∀ m : ℤ, diffusiveSide γ A a t m →
        let l := (3 : ℝ)^m
        let Q := openCube (0 : Vec d) l
        let s := (effectiveDiffusivity P hP m ν : ℝ)
        let ℓ := gaussianLogScale γ
        let δ := K * eta γ
        l ≤ 81 * A * Real.sqrt ℓ ∧
        ∃ E : Set (ShellSequence d), MeasurableSet E ∧
          P.toMeasure Eᶜ ≤ ENNReal.ofReal ((2 + R + (17 : ℝ)^d) * γ^4) ∧
          ∀ j : regularPair d γ, j.1 ∈ E →
            Bounds hg j m ν s a R (T * Real.sqrt ℓ) δ ∧
            ∃ H, greenDifference Q ν a (anchoredStream hg ⟨flipZero j.1, j.2.2⟩) H ∧
              greenNorm Q H ≤ ENNReal.ofReal (δ * l^2 * a⁻¹) := by
  obtain ⟨gB, B, C, hB, hC, hcube⟩ := green_event hgreen d hd c hc
  obtain ⟨gR, R, hR, hregular⟩ := regularity_event d hd c hc
  obtain ⟨gL, L, hL, hscale⟩ := terminal_scale d c hc A hA
  let K := L + (2*C + 1)*B
  let T := (d : ℝ) * Real.sqrt (d + 4)
  have hK : 0 < K := by dsimp [K]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨gS, hsmall⟩ := logarithmic_threshold 1 K zero_lt_one hK
  let g : Ioc (0 : ℝ) (1/32) :=
    ⟨min (min gB.1 gR.1) (min gL.1 gS.1),
      lt_min (lt_min gB.2.1 gR.2.1) (lt_min gL.2.1 gS.2.1),
      (min_le_left _ _).trans ((min_le_left _ _).trans gB.2.2)⟩
  refine ⟨g, R, T, K, hR, hT, hK, ?_⟩
  intro γ hg hγ P hP t ht r hr a ν hν m hm l Q s ℓ δ
  obtain ⟨⟨hγB, hγR⟩, hγL, hγS⟩ := (le_min_iff.trans
    (and_congr le_min_iff le_min_iff)).mp hγ
  have hs : 0 < s := (effectiveDiffusivity P hP m ν).2
  obtain ⟨ha, hl, hside, hl', hrel⟩ := hscale γ hg hγL P hP t ht hr ν hν m hm
  obtain ⟨hδ, hδ'⟩ := small_error hg.1 hK hl hl' (hsmall γ hg.1 hγS).2.2.2
  have hη := eta_pos hg.1
  have hBK : B ≤ K := by dsimp [K]; nlinarith
  have hLK : L ≤ K := le_add_of_nonneg_right (by positivity)
  have hclose : |a / s - 1| ≤ δ := hrel.trans (mul_le_mul_of_nonneg_right hLK hη.le)
  have hratio : a / s ≤ 2 := by linarith only [(abs_le.mp hclose).2, hδ']
  obtain ⟨W, hWm, hWt, hW⟩ := hcube γ hg hγB P hP m ν
  obtain ⟨U, hUm, hUt, hU⟩ := hregular γ hg hγR P hP m ν
  obtain ⟨V, hVm, hVt, hV⟩ := drift_event d hg P hP l (zero_lt_one.trans_le hl) hl'
  obtain ⟨hEm, hEt⟩ := joint_event hP hR hWm hUm hVm hWt hUt hVt
  refine ⟨hside, _, hEm, hEt, ?_⟩
  intro j hj
  obtain ⟨e, -, heb, hload, -⟩ := hW ⟨j.1, j.2.1⟩ hj.1.1.1
  obtain ⟨e', he', heb', -, hnorm⟩ := hW ⟨flipZero j.1, j.2.2⟩ hj.1.1.2
  obtain ⟨_, hreg⟩ := hU (flipZero j.1) hj.1.2
  obtain ⟨hb, hbl⟩ := hV j.1 hj.2
  have hvel : (d : ℝ) * Real.sqrt ((d + 4 : ℝ) * gaussianLogScale γ) = T * Real.sqrt ℓ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ) + 4), ← mul_assoc]
  rw [hvel] at hb hbl
  refine ⟨⟨ha, hs, hratio, hclose, by positivity, hl, hδ, hreg, ?_, hb, hbl⟩, ?_⟩
  · have he : e ≤ δ := heb.trans (mul_le_mul_of_nonneg_right hBK hη.le)
    exact load_mono hload (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (inv_pos.mpr hs).le) (by positivity))
  · obtain ⟨H, hH, hn⟩ := hnorm a ha
    exact ⟨H, hH, hn.trans (ENNReal.ofReal_le_ofReal (green_factor m ha hs he' hC heb' hratio hrel))⟩

end SpontaneousStochasticity.PathResults.GreenVariation
