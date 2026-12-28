module

public import SpontaneousStochasticity.PathResults.Interfaces.Heat
import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Viscous.Data.Series

/-! # Identifying the Green difference on derivatives of the heat evolution -/

open Homogenization MeasureTheory MarkovProcess Set Filter Topology
open scoped ENNReal

namespace SpontaneousStochasticity.PathResults.Pointwise
open Viscous
public section
noncomputable section

variable {d : ℕ} {Q : Set (Vec d)}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {r a : ℝ}

variable {f g : Wave d} {G : Wave d → Wave d}

/-- Locality of the spatial Laplacian in the interior of a cube. -/
theorem lap_eqOn (hQ : IsOpen Q) (he : EqOn f g Q) : EqOn (lap f) (lap g) Q := by
  intro y hy
  have hh : f =ᶠ[𝓝 y] g := eventually_of_mem (hQ.mem_nhds hy) fun _ hx => he hx
  have heq {u v : Vec d → ℝ} (hu : u =ᶠ[𝓝 y] v) :
      euclideanCoordLaplacian u y = euclideanCoordLaplacian v y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : euclideanCoordDeriv i u =ᶠ[𝓝 y] euclideanCoordDeriv i v :=
      (hu.fderiv (𝕜 := ℝ)).fun_comp (fun A => A (basisVec i))
    rw [euclideanCoordSecondDeriv, euclideanCoordSecondDeriv, hi.fderiv_eq]
  have hr := heq (hh.fun_comp Complex.re)
  have hi := heq (hh.fun_comp Complex.im)
  simp only [Function.comp_def] at hr hi
  rw [lap, lap, hr, hi]

theorem mem_cube (hQ : IsOpen Q) (hc : IsCompact (closure Q))
    (hf : ContinuousOn f (closure Q)) : MemLp f ∞ (volume.restrict Q) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  exact memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hQ.measurableSet)
    C ((ae_restrict_mem hQ.measurableSet).mono fun y hy => hC y (subset_closure hy))

/-- The properties of the Green difference at the anchored stream. -/
theorem green_properties (hop : greenOperatorStmt) (hd : 2 ≤ d) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G) :
    let U := openCube z r
    greenNorm U G < ⊤ ∧
      ∀ F, MemLp F ∞ (volume.restrict U) →
        Continuous (G F) ∧ (∀ y ∉ U, G F y = 0) ∧
        (∀ y ∈ U, ‖G F y‖ₑ ≤ greenNorm U G * eLpNorm F ∞ (volume.restrict U)) ∧
        (∀ H, greenDifference U ν a (anchoredStream hg j) H → G F = H F) ∧
        ∀ E, MemLp E ∞ (volume.restrict U) → ∀ c : ℂ, G (F + c • E) = G F + c • G E :=
  (hop d hd z r ν a hr ν.2 ha _ (anchoredStream_continuous hg j).continuousOn
    (fun y _ => anchoredStream_skew hg j y)).2 G hG

/-- Changes of the load outside the open cube have no effect on the Green difference. -/
theorem green_congr (hop : greenOperatorStmt) (hd : 2 ≤ d) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G)
    (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    (he : EqOn f g (openCube z r)) : G f = G g := by
  have hall := (green_properties hop hd hr ha hG).2
  have hae : f =ᵐ[volume.restrict (openCube z r)] g :=
    (ae_restrict_mem (viscousCube_domain z r).1.measurableSet).mono fun _ hy => he hy
  have hgm := hf.ae_eq hae
  have hz : eLpNorm (f - g) ∞ (volume.restrict (openCube z r)) = 0 :=
    (eLpNorm_eq_zero_iff (by simp)).mpr (hae.mono fun _ hy => sub_eq_zero.mpr hy)
  have he' := (hall f hf).2.2.2.2 g hgm (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg] at he'
  rw [← sub_eq_zero, ← he']
  funext y
  by_cases hy : y ∈ openCube z r
  · have hb := (hall _ (hf.sub hgm)).2.2.1 y hy
    rw [hz, mul_zero] at hb
    exact enorm_eq_zero.mp (le_bot_iff.mp hb)
  exact (hall _ (hf.sub hgm)).2.1 y hy

/-- The reference Green equation identifies the viscous potential of a
scaled load. Uniqueness of the difference permits any reference solution. -/
theorem green_cancel (hop : greenOperatorStmt) (hd : 2 ≤ d) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G)
    (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    (hv : greenValue (openCube z r) a 0 ((a : ℂ) • f) g) :
    greenValue (openCube z r) ν (anchoredStream hg j) ((a : ℂ) • f)
      ((a : ℂ) • G f + g) := by
  classical
  have hall := (green_properties hop hd hr ha hG).2
  have hm := hf.const_smul (a : ℂ)
  obtain ⟨u, _, hu, _, _⟩ := hG _ hm
  let H := fun F => if F = (a : ℂ) • f then u - g else G F
  have hH : greenDifference (openCube z r) ν a (anchoredStream hg j) H := by
    intro F hF
    unfold H
    split
    · subst F
      exact ⟨u, g, hu, hv, rfl⟩
    exact hG F hF
  have eq := (hall _ hm).2.2.2.1 H hH
  have h0 := (hall f hf).2.2.2.2 f hf (-1)
  simp only [neg_one_smul, add_neg_cancel] at h0
  have hs := (hall 0 (MemLp.zero ..)).2.2.2.2 f hf (a : ℂ)
  rw [zero_add, h0, zero_add] at hs
  rw [hs, show H ((a : ℂ) • f) = u - g by simp [H]] at eq
  rwa [eq, sub_add_cancel]

/-- Pointwise control by the real value of the full operator norm. -/
theorem green_bound (hop : greenOperatorStmt) (hd : 2 ≤ d) (hr : 0 < r) (ha : 0 < a)
    (hG : greenDifference (openCube z r) ν a (anchoredStream hg j) G)
    (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ y ∈ openCube z r, ‖f y‖ ≤ C)
    (hx : x ∈ openCube z r) : ‖G f x‖ ≤ (greenNorm (openCube z r) G).toReal * C := by
  obtain ⟨hfin, hp⟩ := green_properties hop hd hr ha hG
  have he := (hp f hf).2.2.1 x hx
  have hm : eLpNorm f ∞ (volume.restrict (openCube z r)) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound
      ((ae_restrict_mem (viscousCube_domain z r).1.measurableSet).mono hb)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin.ne ENNReal.ofReal_ne_top)
    (he.trans (mul_le_mul_right hm _))
  rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hh

end
end
end SpontaneousStochasticity.PathResults.Pointwise
