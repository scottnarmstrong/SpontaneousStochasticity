module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Slope
import SpontaneousStochasticity.Fixed.PhysicalCarrier

/-! # The comparison on each cell with the prescribed slope -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section3.Cutoff

private theorem corrector_cost {K C p D r Y : ℝ} (hK : 0 < K) (hp : 0 ≤ p) (hpC : p ≤ C)
    (hD : 0 ≤ D) (hDr : D ≤ r) (hY : 1 ≤ Y) (hr : r ≤ 2*Y) :
    K * p * D * (1 + D) ≤ 3*K*C * (r*Y^3) := by
  have hc := hp.trans hpC
  have hr' := hD.trans hDr
  have hy := zero_le_one.trans hY
  have h1 : 1+D ≤ 3*Y := by linarith only [hY,hDr,hr]
  calc
    _ ≤ K*C*r*(3*Y) := by gcongr
    _ = 3*K*C*(r*Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hY (by norm_num : (3:ℕ) ≠ 0)) hr') (by positivity)

/-- Restrict the given solution, subtract its affine Dirichlet comparison
and apply the oscillation estimate to the difference. -/
theorem child (d : ℕ) [NeZero d] (C B L : ℝ) (hC : 0 < C) (hB : 0 ≤ B) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P),
      0 < γ → ∀ (ν : Set.Ioi (0 : ℝ)) (m h l : ℤ), 0 ≤ h →
    ∀ β : ℝ, β ≤ 1/4 → ∀ (y : Vec d) (b : Bool) (ω : OmegaReg d γ) (r Y : ℝ),
      0 ≤ r → 1 ≤ Y → r ≤ 2*Y →
      let s := effectiveDiffusivity P hP m ν
      let t := effectiveDiffusivity P hP (m+h) ν
      let U := cube y (m+2)
      let W := cube y (m+1)
      let a := coeff ν m b ω.val
      defect ν m (m+2) y b s ω.val ≤ r →
      ∀ (ζ : Vec d → ℝ) (C₀ M D : ℝ), 1 ≤ M → LocalBounds ζ m β ν s C₀ M D y a →
      ∀ (V : Set (Vec d)), U ⊆ V →
      ∀ (f : H1Function V) (F : Vec d → Vec d),
        PairAt (coeff ν (m+h) b ω.val) (m+h) β t f F →
        let g := recentered hP ν m h ω.val b f.toFun F y
        loadSize m β s U g ≤ ENNReal.ofReal (L*r) →
        ∀ p : Vec d, vecNorm p ≤ C →
        (∃ c : ℝ, (3 : ℝ)^(-m) * normalizedL2On U (fun x => f.toFun x - vecDot p x - c) ≤
            C * (3 : ℝ)^(-l) + B*(r*Y^3)) →
        ∃ w : H1Function U, isDirichletCellPotential U a p w ∧
          ContinuousOn w.toFun (closure W) ∧
          Solves a U (f.toFun - w.toFun) (f.grad - w.grad) g ∧
          localSize m β ν s W (f.toFun - w.toFun) (f.grad - w.grad) g ≤
            ENNReal.ofReal (M * (C * (3 : ℝ)^(-l) + K*(r*Y^3))) := by
  obtain ⟨A,hA,hcorr⟩ := corrector d
  refine ⟨B+27*A*C+L, by positivity, ?_⟩
  intro γ cstar P hP hγ ν m h l hh β hb y b ω r Y hr hY hrY s t U W a
    hD ζ C₀ M D hM hloc V hUV f F hp g hload p hpC happrox
  have hY₀ := zero_le_one.trans hY
  obtain ⟨hpos,u,hu,hcor⟩ := hcorr ν m (m+2) y b s s.2 ω.val p
  have hcor' := hcor.trans (corrector_cost hA (vecNorm_nonneg _) hpC hpos hD hY hrY)
  obtain ⟨_,_,ha⟩ := Fixed.exists_fixed_skew_elliptic_on_openCube ν _
    (signedContinuous m b ω.val) (signedTranspose m b ω.val) y (m+2)
  have hU := Resolvent.killed_openCube_domain y ((3:ℝ)^(m+2))
  let w := f.restrict hU.isOpen hUV
  have hwu : Loaded a β w g := (window hP hγ ν m h hh ω b f F hb hp y _ hUV _ hload).1
  have hc : ContinuousOn w.toFun (closure W) :=
    hp.1.mono (closure_mono ((nested y (by omega : m+1 ≤ m+2)).trans hUV))
  obtain ⟨v,hv,hcv,hsol,hsize⟩ := cell_bound ha hloc hM hwu hc hu
    (by positivity) (by positivity) (by positivity) happrox hcor' hload
  refine ⟨v,hv,hcv,hsol,hsize.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans hM)))⟩
  have hh' := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr (one_le_pow₀ hY (n := 3))) hL.le
  linarith only [hh']

end SpontaneousStochasticity.BlockExpansion.AffineGroup
