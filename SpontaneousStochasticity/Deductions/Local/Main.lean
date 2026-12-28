module

public import SpontaneousStochasticity.UniformRates.Interfaces.Whitney
public import SpontaneousStochasticity.Deductions.Local.Cell
public import SpontaneousStochasticity.Deductions.Local.Integral
import SpontaneousStochasticity.UniformRates.Whitney.Main
import SpontaneousStochasticity.UniformRates.Summation.Layers
import SpontaneousStochasticity.UniformRates.Summation.Majorant
import SpontaneousStochasticity.UniformRates.Summation.Moment
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Assembly of the uniform rates in Proposition 2.5 -/

public section

namespace SpontaneousStochasticity.Deductions.Local

open UniformRates UniformRates.Summation
open Interfaces.Iterate BlockExpansion

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

/-- Proposition 2.5. The sensitivity bound gives the same viscosity power
for the diffusivity times the local pairing moment at every smaller scale. -/
private theorem pairing_moment_bound (size : Scaling) (d : ℕ) {cstar C κ : ℝ} (hc : 0 < cstar) (hC : 0 < C)
    (hκ : κ < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ Creg : ℝ, sensitivityBound d cstar Creg γ κ C →
      ∀ M : ℤ, ∃ A : ℝ, 0 < A ∧
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
          (ν : Ioi (0 : ℝ)), ν.1 ≤ 1 → ∀ n : ℤ, n ≤ M →
          ENNReal.ofReal (effectiveDiffusivity P hP n ν : ℝ) *
            Pairing.localPairingFourthMoment hP Creg n ν ≤ ENNReal.ofReal (A * ν.1 ^ κ) := by
  obtain ⟨γ₀, hγ₀, _, hsize⟩ := size d cstar hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hg hs Creg hrate M
  let L := 2 * Real.sqrt (1 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (M : ℝ)))
  have hL : 0 < L := by unfold L; positivity
  refine ⟨C / Real.sqrt γ * L ^ (1 - κ), by positivity, ?_⟩
  intro P hP ν hν n hn
  have hub := profile_le hc hg ν.property hν hn (hsize γ hg hs P hP n ν).2.1.2
  exact weighted_moment_le (effectiveDiffusivity P hP n ν).property hub ν.property
    (Real.sqrt_pos.mpr hg) hC hκ ((le_add_left le_rfl).trans (hrate P hP n ν))

/-- After applying sensitivity, the expected cell bound depends on the
scale of the cell but is independent of its center. -/
private theorem cell_bound {d : ℕ} (z : Vec d) (n : ℤ) (β : ℝ)
    {K D s A t : ℝ} (hK : 0 < K) (hD : 0 < D) {ρ : ℝ≥0∞}
    (h : ENNReal.ofReal s * ρ ≤ ENNReal.ofReal (A * t)) :
    ENNReal.ofReal (K * D * (volume (openCube z ((3 : ℝ) ^ n))).toReal *
      (3 : ℝ) ^ (-2 * β * (n : ℝ)) * s) * ρ ≤
    ENNReal.ofReal (K * D * A * (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n))).toReal *
      (3 : ℝ) ^ (-2 * β * (n : ℝ)) * t) := by
  have ha : 0 < (3 : ℝ) ^ n := by positivity
  rw [Classical.volume_openCube_side z ha, Classical.volume_openCube_side 0 ha]
  let L := K * D * (ENNReal.ofReal (((3 : ℝ) ^ n) ^ d)).toReal * (3 : ℝ) ^ (-2 * β * (n : ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  rw [ENNReal.ofReal_mul hL, mul_assoc]
  refine (mul_le_mul_right h (ENNReal.ofReal L)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hL]
  congr 1
  unfold L
  ring

/-- Proposition 2.5, second estimate. Summing the localized pairing bounds
on a common event preserves the sensitivity exponent for the supremum over
all unit loads, uniformly above a positive discount floor. -/
theorem gradientRate (size : Scaling) (hpart : whitneyPartitionStmt) (hcell : whitneyCellStmt) :
    gradientRateStmt := by
  intro d inst hd cstar hc κ C _ hκ hC
  obtain ⟨D, hD, hpartition⟩ := hpart d hd
  obtain ⟨γ₁, hγ₁, hcap, hlocal⟩ := hcell d hd cstar hc
  obtain ⟨γ₂, hγ₂, hmom⟩ := pairing_moment_bound size d hc hC hκ
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (min_le_left _ _).trans hcap, ?_⟩
  intro γ hg hs hrate M l
  let β := regularityConstant d cstar hc * Real.sqrt γ
  let m : ℤ := (M : ℕ)
  let r := (3 : ℝ) ^ (M : ℕ)
  let Q := openCube (0 : Vec d) r
  let n (i : ℕ) := m - 2 - (i : ℤ)
  let z (i : ℕ) (k : Fin d → ℤ) : Vec d :=
    fun a => (3 : ℝ) ^ (n i - 1) * (k a : ℝ)
  let W (i : ℕ) (k : Fin d → ℤ) := openCube (z i k) ((3 : ℝ) ^ n i)
  let v (i : ℕ) := (volume (openCube (0 : Vec d) ((3 : ℝ) ^ n i))).toReal
  obtain ⟨χ, Z, _, _, hcount, htest, _, hsplit⟩ := hpartition M
  let φ (i : ℕ) (k : Fin d → ℤ) (x : Vec d) :=
    (faceCutoff M (n i) x - faceCutoff M (n i + 1) x) * χ i (x - z i k)
  obtain ⟨hβ, hcells⟩ := hlocal γ hg (hs.trans (min_le_left _ _))
  obtain ⟨K, hK, hY⟩ := hcells M l
  obtain ⟨A, hA, hpair⟩ := hmom γ hg (hs.trans (min_le_right _ _)) _ hrate m
  have hV : 0 < (volume Q).toReal := by
    have hr : 0 < r := by unfold r; positivity
    unfold Q
    rw [Classical.volume_openCube_side _ hr, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    exact pow_pos hr _
  obtain ⟨L, hL, hsum⟩ := layer_sum_bound hβ hD hV (mul_pos (mul_pos hK hD) hA)
    m (fun i => (Z i).card) v hcount
  refine ⟨L, hL, ?_⟩
  intro lam hl P hP ν hν
  let R (j : ShellSequence d) (f : UnitLoad Q) :=
    killedResolventOnSamples ⟨hg, hs.trans ((min_le_left _ _).trans hcap)⟩ j 0 r ν.2 lam.2.le f.1.1
  let J (j : ShellSequence d) (f g : UnitLoad Q) :=
    ν.1 * inner ℝ (gradient (R (ShellField.negateSequence j) g)) (gradient (R j f))
  let w (j : ShellSequence d) (f g : UnitLoad Q) (x : Vec d) :=
    ν.1 * inner ℝ (gradient (R (ShellField.negateSequence j) g) x) (gradient (R j f) x)
  let I (i : ℕ) (k : Fin d → ℤ) (j : ShellSequence d) (f g : UnitLoad Q) :=
    ∫ x in W i k, φ i k x * w j f g x
  let b (i : ℕ) := K * D * A * v i * (3 : ℝ) ^ (-2 * β * (n i : ℝ)) * ν.1 ^ κ
  refine (lintegral_sup_le_of_hasSum (μ := P.toMeasure) Z I J b ?_ ?_).trans
    (hsum _ (Real.rpow_nonneg ν.property.le κ))
  · intro j f g
    have hi : IntegrableOn (w j f g) Q :=
      (L2.integrable_inner (𝕜 := ℝ) (gradient (R (ShellField.negateSequence j) g))
        (gradient (R j f))).const_mul ν.1
    unfold J
    rw [L2.inner_def, ← integral_const_mul]
    exact hsplit _ hi
  · intro i k hk
    have hn : n i + 2 ≤ m := by unfold n; omega
    obtain ⟨hsub, hdiff, hcomp, hsupp, _, hsize⟩ := htest i k hk
    obtain ⟨Y, hmeas, hdom, hint⟩ :=
      hY lam hl P hP ν hν (n i) (z i k) hn hsub (φ i k) D hD hdiff hcomp hsupp hsize
    exact ⟨Y, hmeas, hdom, hint.trans (cell_bound (z i k) (n i) β hK hD
      (hpair P hP ν hν (n i) (by omega)))⟩

private theorem remove_weight {b w g K : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) (hw : b * g ≤ w)
    (v ρ : ℝ≥0∞) (h : v + ENNReal.ofReal w * ρ ≤ ENNReal.ofReal K) :
    v + ENNReal.ofReal g * ρ ≤ ENNReal.ofReal (b⁻¹ * K) := by
  have hi := (inv_pos.mpr hb).le
  have h₁ : 1 ≤ b⁻¹ := by rw [← one_div, one_le_div hb]; exact hb₁
  have h₂ : g ≤ b⁻¹ * w := by
    rw [inv_mul_eq_div, le_div_iff₀ hb, mul_comm]
    exact hw
  rw [ENNReal.ofReal_mul hi]
  refine le_trans ?_ (mul_le_mul_right h (ENNReal.ofReal b⁻¹))
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hi]
  refine add_le_add ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₂) ρ)
  have he := ENNReal.ofReal_le_ofReal h₁
  rw [ENNReal.ofReal_one] at he
  simpa only [one_mul] using mul_le_mul_left he v

/-- Proposition 2.5, first estimate. Retain the strict upper bound on the
exponent supplied by the integer block iteration. -/
theorem sensitivity (hi₀ : rateIterateStmt) (reg : Regularity) (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ κ C γ₀ : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        sensitivityBound d cstar (regularityConstant d cstar hc) γ κ C := by
  obtain ⟨b, C, γ₀, hb, hb₁, hC, hγ₀, hcap, hκ, hκ₁, hi⟩ :=
    hi₀ d cstar hc hd _ (reg d cstar hc)
  refine ⟨b / Real.log 3, b⁻¹ * C, γ₀, hκ, hκ₁, mul_pos (inv_pos.mpr hb) hC,
    hγ₀, hcap, ?_⟩
  intro γ hg hs P hP m ν
  obtain ⟨_, w, ht, hbound⟩ := hi γ hg hs
  obtain ⟨h₁, h₂, h₃⟩ := hbound P hP ν m
  rw [mul_assoc b⁻¹]
  exact remove_weight hb hb₁ ht.2.2.1 _ _ (h₁.trans (ENNReal.ofReal_le_ofReal (h₂.trans h₃)))

/-- Proposition 2.5. The boundary decomposition and integration in viscosity
retain the power obtained from the sensitivity. -/
private theorem rate (hi₀ : rateIterateStmt) (reg : Regularity)
    (hgrad : gradientRateStmt) (hint : viscosityRateStmt) : rateStmt := by
  intro d cstar hd hc
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  obtain ⟨κ, C, γ₁, hk, hk₁, hC, hγ₁, _, hb⟩ := sensitivity hi₀ reg d hd cstar hc
  obtain ⟨γ₂, hγ₂, hcap, hp⟩ := hgrad d hd cstar hc κ C hk hk₁ hC
  refine ⟨κ, hk, hk₁, C, min γ₁ γ₂, hC, lt_min hγ₁ hγ₂,
    (min_le_right _ _).trans hcap, ?_⟩
  intro γ hg hs
  have h₁ := hb γ hg (hs.trans (min_le_left _ _))
  refine ⟨h₁, ?_⟩
  intro M l
  obtain ⟨K, hK, hpair⟩ := hp γ hg (hs.trans (min_le_right _ _)) h₁ M l
  refine ⟨K / κ, div_pos hK hk, ?_⟩
  intro lam hl P hP
  have hp' := hpair lam hl P hP
  refine ⟨?_, hint d hd γ cstar _ P hP M lam κ K hk hK hp'⟩
  intro ν hν
  have hle : K ≤ K / κ := (le_div_iff₀ hk).mpr (mul_le_of_le_one_right hK.le hk₁.le)
  exact (hp' ν hν).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ν.2.le _)))

/-- Proposition 2.5. Use one regularity witness for the iteration and both signs
on the cells, sum by distance to the boundary, and integrate in viscosity. -/
theorem rate_of_packets (pair : pairingStmt) (size : Scaling)
    (contract : Interfaces.Contract.contractionStmt) (reg : Regularity)
    (shell : shellMomentsStmt) (hl : killedSkewResolventL2_linfStmt)
    (he : killedSkewResolventL2_energyStmt) (hn : newtonian_fieldStmt)
    (htwo : TwoViscosity) : rateStmt :=
  rate (rateIterate pair size contract) reg
    (gradientRate size UniformRates.whitneyPartition (whitneyCell pair reg size shell hl he hn))
    (viscosityRate htwo)

end SpontaneousStochasticity.Deductions.Local
