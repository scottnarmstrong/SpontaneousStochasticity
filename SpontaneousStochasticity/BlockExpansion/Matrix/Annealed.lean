module

public import SpontaneousStochasticity.BlockExpansion.Matrix.Control
public import SpontaneousStochasticity.BlockExpansion.Matrix.Moments
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.BlockExpansion.Matrix.Difference
import SpontaneousStochasticity.BlockExpansion.Matrix.Spatial

/-! # Annealed estimates for affine solutions and harmonic differences -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Interfaces.Common

private noncomputable abbrev cost (A F T L D J H G : ℝ) :=
  L * (2 * (A * D * H + F * J * (1+J)) + T * G)

private theorem error_moment {A F T L D J H G t : ℝ} (ha : 0 < A) (hf : 0 < F)
    (ht : 0 < T) (ht₁ : t ≤ 1) (hJ : 0 ≤ J)
    {M X W Y Z : ShellSequence d → ℝ}
    (hm : Bound P 16 L M) (hx : Bound P 32 (D*t) X) (hw : Bound P 32 (J*t) W)
    (hy : Bound P 32 H Y) (hz : Bound P 16 (G*t) Z) :
    Bound P 8 (cost A F T L D J H G * t)
      (fun ω => M ω * errorSize A F T (X ω) (W ω) (Y ω) (Z ω)) := by
  have hw' := hw.enlarge (mul_le_of_le_one_right hJ ht₁)
  have h₁ := ((hx.scale ha.le).mul hy 16 (by norm_num) (by norm_num))
  have h₂ := (hw.scale hf.le).mul
    ((Bound.one P (by norm_num : (32 : ℝ≥0∞) ≠ 0)).add hw' (by norm_num)) 16
    (by norm_num) (by norm_num)
  have h₃ := ((h₁.add h₂ (by norm_num)).scale (by norm_num : (0 : ℝ) ≤ 2)).add
    (hz.scale ht.le) (by norm_num)
  exact (hm.mul h₃ 8 (by norm_num) (by norm_num)).enlarge (by unfold cost; exact le_of_eq (by ring))

/-- The comparison error has eighth norm of order square root of the disorder.
The stationary representative and its bound can be chosen before the Dirichlet solution. -/
theorem comparison (hf : cutoffFieldsStmt) (hl : localEstimatesStmt)
    (hb : belowCutoffStmt) (hg : mollifiedGradientStmt) (hd : 2 ≤ d) (hc : 0 < cstar)
    {ζ : Vec d → ℝ} (hζ : IsKernel ζ) :
    letI : NeZero d := ⟨by omega⟩
    ∀ R : ℝ, isCutoffPairingRegularityConstant d cstar R →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ δ →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (b : Bool) (e : Vec d), vecNorm e = 1 →
    ∃ Y E : ShellSequence d → ℝ, Bound P 8 C Y ∧ Bound P 8 (C * Real.sqrt γ) E ∧
      let V := cube (0 : Vec d) (m+2)
      let s := effectiveDiffusivity P hP m ν
      let β := R * Real.sqrt γ
      ∀ᵐ ω ∂P.toMeasure, ∃ u : H1Function V,
        u.grad =ᵐ[volume.restrict V] gradient hP ν m b e ω ∧
        Controlled m 0 β s (coeff ν m b ω) u (Y ω) ∧
        ∀ w : H1Function V, isDirichletCellPotential V (coeff ν m b ω) e w →
          Controlled m 0 β s (coeff ν m b ω) (u-w) (E ω) := by
  let : NeZero d := ⟨by omega⟩
  intro R hR
  obtain ⟨A,F,T,hA,hF,hT,hdiff⟩ := difference hd hζ
  obtain ⟨L,δ₁,hL,h₁,hδ,_,H₁⟩ := hl d cstar hc hd R hR ζ hζ
  obtain ⟨U,δ₂,hU,h₂,_,_,H₂⟩ := hb d cstar hc hd R hR
  obtain ⟨B,δ₃,hB,h₃,_,H₃⟩ := hf d cstar hc hd
  obtain ⟨G,δ₄,hG,h₄,_,H₄⟩ := hg d cstar hc hd ζ hζ
  let D (k : ℕ) := B * 3^(d*k) * (32 : ℝ)^2
  let H := Real.sqrt ((9 : ℝ)^d) * U
  let C := cost A F T L (D 3) (D 2) H G
  refine ⟨max U C,min (min δ₁ δ₂) (min δ₃ δ₄),lt_max_of_lt_left hU,by positivity,?_⟩
  intro γ hγ hsmall P hP ν m b e he
  rw [le_min_iff, le_min_iff, le_min_iff] at hsmall
  let s := effectiveDiffusivity P hP m ν
  obtain ⟨M,J,_,_,hMJ,hM,_,hloc⟩ := H₁ γ hγ hsmall.1.1 P hP m ν 0
  have hm : Bound P 64 L M := ⟨hL.le,fun ω => zero_le_one.trans (hMJ ω).1,
    by simpa only [Moment, ENNReal.ofReal_ofNat] using hM⟩
  obtain ⟨⟨v,hv⟩,hY⟩ := H₂ γ hγ hsmall.1.2 P hP ν m m le_rfl (by simp) b e he
  have hy := hY v hv 0
  unfold Moment at hy
  rw [ENNReal.ofReal_ofNat] at hy
  obtain ⟨hy',hyf⟩ := Bound.real hU.le (by norm_num) hy
  have hz := smooth_moment hP ν m b e hζ (H₄ γ hγ hsmall.2.2 P hP m ν b e he)
  obtain ⟨hz',hzf⟩ := Bound.real (by positivity) (by norm_num) hz
  have hD (k : ℕ) : Bound P 32 (D k * Real.sqrt γ) (fun ω => |err ν s m (m+k) b ω|) := by
    have hh := ((H₃ γ hγ hsmall.2.1 P hP m ν 0 32 (by norm_num) b).2.2 k).2
    unfold Moment at hh
    rw [ENNReal.ofReal_ofNat] at hh
    exact Bound.abs (by unfold D; positivity) hh
  have hγ' : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hδ, hsmall.1.1])
  have herr := error_moment hA hF hT hγ' (by unfold D; positivity)
    (hm.lower (by norm_num)) (hD 3) (hD 2)
    (hy'.scale (Real.sqrt_nonneg ((9 : ℝ)^d))) (hz'.lower (by norm_num))
  refine ⟨_,_,(hy'.lower (by norm_num)).enlarge (le_max_left U C),
    herr.enlarge (mul_le_mul_of_nonneg_right (le_max_right U C) (Real.sqrt_nonneg _)),?_⟩
  intro V s' β
  filter_upwards [hloc,hv.2.2,hyf,hzf] with ω hω hvω hyω hzω
  have hd' := hdiff hP ν s m b ω e he β L (M ω) (J ω) _ _ (hm.nn ω) (hy'.nn ω) (hz'.nn ω)
    (hω b) (gradient hP ν m b e ω) (v ω) hvω.1 hvω.2.2
    (ENNReal.ofReal_toReal hyω.ne).symm.le (ENNReal.ofReal_toReal hzω.ne).symm.le
  exact hd'

end SpontaneousStochasticity.BlockExpansion.Matrix
