module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Child
import SpontaneousStochasticity.BlockExpansion.AffineGroup.Cover
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Affine approximation on a whole group for fixed coefficients -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section3.Cutoff

private theorem center_mem (x : Vec d) (j : ℤ) : x ∈ cube x j := by
  rw [cube, Classical.openCube_eq_supBall x (by positivity)]
  exact Metric.mem_ball_self (by positivity)

/-- Proposition 5.3, Step 3 for fixed samples satisfying all local estimates.
Both constants in the affine comparison are independent of the normalized data. -/
theorem deterministic (hsk : smoothSkewStmt) (hCac : cutoffCaccioppoliStmt)
    (d : ℕ) (hd : 2 ≤ d) (R C₀ : ℝ) (ζ : Vec d → ℝ) (hζ : IsKernel ζ) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ C₀ ≤ C ∧ ∀ k l : ℤ, 2 ≤ k → 2 ≤ l →
    ∃ K : ℝ, 0 < K ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P),
      0 < γ → ∀ (ν : Set.Ioi (0 : ℝ)) (m h : ℤ), 0 ≤ h →
    ∀ β : ℝ, 0 < β → β ≤ 1/4 → β*(h : ℝ) ≤ R →
    ∀ (x : Vec d) (G : Finset (Vec d)), IsGroup m k x G →
    ∀ (ω : OmegaReg d γ) (r Y : ℝ), (3 : ℝ)^(-(h : ℝ)/2) ≤ r → 1 ≤ Y → r ≤ 2*Y →
      let s := effectiveDiffusivity P hP m ν
      let t := effectiveDiffusivity P hP (m+h) ν
      let U := cube x (m+k+l+1)
      let V := cube (0 : Vec d) (m+h+1)
      t.val/s.val ≤ 6 → U ⊆ V →
      derivativeSize hP ν m h U ω.val ≤ ENNReal.ofReal r →
      ∀ b : Bool, ellipticity ν m (m+k+l+1) x b s ω.val ≤ Y →
        defect ν m (m+k+l) x b s ω.val ≤ r →
        (∀ y ∈ G, defect ν m (m+2) y b s ω.val ≤ r) →
      ∀ M D : Vec d → ℝ, (∀ y ∈ G, 1 ≤ M y ∧
        LocalBounds ζ m β ν s C₀ (M y) (D y) y (coeff ν m b ω.val)) →
      ∀ (f : H1Function V) (F : Vec d → Vec d),
        PairAt (coeff ν (m+h) b ω.val) (m+h) β t f F →
        holderPairNorm (m+h) β t V f.toFun F ≤ 1 →
        ∃ p : Vec d, vecNorm p ≤ C ∧ ∀ y ∈ G,
          let Q := cube y (m+2)
          let W := cube y (m+1)
          let a := coeff ν m b ω.val
          let g := recentered hP ν m h ω.val b f.toFun F y
          ∃ u : H1Function Q, isDirichletCellPotential Q a p u ∧
            ContinuousOn u.toFun (closure W) ∧
            Solves a Q (f.toFun - u.toFun) (f.grad - u.grad) g ∧
            localSize m β ν s W (f.toFun - u.toFun) (f.grad - u.grad) g ≤
              ENNReal.ofReal (M y * (C * (3 : ℝ)^(-l) + K*(r*Y^3))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C,hC,hslope⟩ := slope hCac d hd R
  refine ⟨max C C₀, lt_max_of_lt_left hC, le_max_right _ _, ?_⟩
  intro k l hk hl
  let N := (k+l+1).toNat
  have hN : (N : ℤ) = k+l+1 := Int.toNat_of_nonneg (by omega)
  obtain ⟨L,hL,hpin⟩ := pinned_load hsk d hd ζ hζ R N
  obtain ⟨B,hB,hparent⟩ := hslope k l hk hl (3^N*L) (by positivity)
  obtain ⟨K,hK,hchild⟩ := child d C B L hC hB hL
  refine ⟨K,hK,?_⟩
  intro γ cstar P hP hγ ν m h hh β hb hb' hR x G hG ω r Y hr hY hrY s t U V
    hst hUV hder b hZ hD hcell M D hlocal f F hp htop
  have hr₀ : 0 ≤ r := le_trans (by positivity) hr
  have hpin' := hpin hP ν m h ω.val b β r x V hh hb.le hb' hR hr
  rw [show m+N = m+k+l+1 by omega] at hpin'
  have hload := hpin' hst hder hUV f.toFun F hp.1 htop
  have hx := restrict_load (N := N) (j := m+k+l) (by omega) hb.le hb' s.2
    (Set.Subset.refl U) (hload x (center_mem _ _))
  rw [← mul_assoc] at hx
  obtain ⟨p,hpC,happrox⟩ := hparent hP hγ ν m h (m+k+l) rfl hh β hb hb' hR
    x b ω r Y hr₀ hY hrY hZ hD V hUV f F hp htop hx
  refine ⟨p,hpC.trans (le_max_left _ _), ?_⟩
  intro y hy Q W a g
  have hym := ((hG.2 y).mp hy).2
  have hQU : Q ⊆ U := (child_subset hk hym).trans (nested x (by omega))
  have hg := restrict_load (N := 0) (j := m) (by omega) hb.le hb' s.2 hQU
    (hload y (hQU (center_mem y _)))
  rw [pow_zero, one_mul] at hg
  obtain ⟨hm,hlo⟩ := hlocal y hy
  obtain ⟨u,hu,hc,hsol,he⟩ := hchild hP hγ ν m h l hh β hb' y b ω r Y hr₀ hY hrY
    (hcell y hy) ζ C₀ (M y) (D y) hm hlo V (hQU.trans hUV) f F hp hg p hpC (happrox y hym)
  exact ⟨u,hu,hc,hsol,he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) le_rfl)
    (zero_le_one.trans hm)))⟩

end SpontaneousStochasticity.BlockExpansion.AffineGroup
