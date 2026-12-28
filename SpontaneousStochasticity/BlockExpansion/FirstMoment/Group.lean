module

public import SpontaneousStochasticity.BlockExpansion.FirstMoment.Cell
import SpontaneousStochasticity.LocalBlock.MatrixPairing
import Homogenization.Ambient.BlockMatrix

/-! # Summing the affine terms before taking absolute values -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.FirstMoment

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing PairingScaling
open Interfaces.Common Interfaces.Contract Interfaces.Dirmean Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The simultaneous bounds for one cell, including the signed matrix identity. -/
structure CellData (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (ω : ShellSequence d) (β s : ℝ)
    (χ : Vec d → ℝ) (y : Vec d) (N : Mat d) (K X : ℝ) : Prop where
  scale : PairBound ν m ω β s y X
  affine : ∀ (adj : Bool) (p : Vec d) (u : H1Function (cube y (m+2))),
    isDirichletCellPotential (cube y (m+2)) (coeff ν m adj ω) p u →
    ContinuousOn u.toFun (closure (cube y (m+1))) →
    holderPairNorm m β s (cube y (m+1)) u.toFun 0 ≤ ENNReal.ofReal (K * vecNorm p)
  matrix : ∀ (p q : Vec d) (u v : H1Function (cube y (m+2))),
    isDirichletCellPotential (cube y (m+2)) (coeff ν m false ω) p u →
    isDirichletCellPotential (cube y (m+2)) (coeff ν m true ω) q v →
    let f := weighted (fun z => χ (z-y)) u.grad v.grad
    IntegrableOn f (cube y m) ∧ vecDot p (matVecMul N q) = (ν.1 / s) * volumeAverage (cube y m) f

/-- The common slope and its collection of local approximations for one orientation. -/
def Approx (hP : ShellLaw d γ cstar P) (ν : Set.Ioi (0 : ℝ)) (m h : ℤ)
    (ω : ShellSequence d) (β s C : ℝ) (G : Finset (Vec d)) (D : Vec d → ℝ)
    (adj : Bool) (f : H1Function (cube (0 : Vec d) (m+h+1))) (F : Vec d → Vec d) : Prop :=
  ∃ p : Vec d, vecNorm p ≤ C ∧ ∀ y ∈ G,
    let U := cube y (m+2)
    let W := cube y (m+1)
    let A := coeff ν m adj ω
    let L := recentered hP ν m h ω adj f.toFun F y
    ∃ u : H1Function U, isDirichletCellPotential U A p u ∧
      ContinuousOn u.toFun (closure W) ∧
      Solves A U (f.toFun - u.toFun) (f.grad - u.grad) L ∧
      localSize m β ν s W (f.toFun - u.toFun) (f.grad - u.grad) L ≤ ENNReal.ofReal (D y)

variable {ν : Set.Ioi (0 : ℝ)} {m h k l : ℤ} {ω : ShellSequence d}
  {β s t C B : ℝ} {χ φ : Vec d → ℝ} {G : Finset (Vec d)}
  {N : Vec d → Mat d} {K X D : Vec d → ℝ}

theorem approx_controlled {hP : ShellLaw d γ cstar P}
    (hd : ∀ y ∈ G, CellData ν m ω β s χ y (N y) (K y) (X y))
    (hK : ∀ y ∈ G, 0 ≤ K y)
    (hw : ∀ y ∈ G, cube y (m+1) ⊆ cube (0 : Vec d) (m+h+1))
    {adj : Bool} {f : H1Function (cube (0 : Vec d) (m+h+1))} {F : Vec d → Vec d}
    (hf : PairAt (coeff ν (m+h) adj ω) (m+h) β t f F)
    (ha : Approx hP ν m h ω β s C G D adj f F) :
    ∃ p : Vec d, vecNorm p ≤ C ∧ ∀ y ∈ G,
      let a := coeff ν m adj ω
      let W := cube y (m+1)
      ∃ u : H1Function (cube y (m+2)), isDirichletCellPotential (cube y (m+2)) a p u ∧
        Controlled a m β s W u.grad (K y * C) ∧
        Controlled a m β s W (f.grad - u.grad) (D y) := by
  obtain ⟨p,hp,ha⟩ := ha
  refine ⟨p,hp,fun y hy => ?_⟩
  obtain ⟨u,hu,hc,he,hb⟩ := ha y hy
  have ho := cube_open y (m+1)
  have hU := cube_mono y (show m+1 ≤ m+2 by omega)
  have hV := hw y hy
  have hcont := hf.1.mono (closure_mono hV)
  exact ⟨u, hu, controlled_affine ho hU hu hc (((hd y hy).affine adj p u hu hc).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (hK y hy)))),
    controlled_sub ho hU hV hcont hc (recentered_continuous hP ν m h ω adj
      hcont (hf.2.1.mono (closure_mono hV)) y) he hb⟩

theorem abs_test {r : ℤ} {Q : Set (Vec d)} (hφ : IsLocalPairingTest r Q φ) (x : Vec d) :
    |φ x| ≤ 1 :=
  ENNReal.ofReal_le_one.mp ((le_iSup (fun x => ENNReal.ofReal |φ x|) x).trans
    ((le_add_right le_rfl).trans hφ.2.2.2))

private theorem sum_bound {p q : Vec d} {c : ℝ} {a e : Vec d → ℝ}
    (hc : |c| ≤ 1) (hp : vecNorm p ≤ C) (hq : vecNorm q ≤ C)
    (hb : ∀ y ∈ G, |a y - c * vecDot p (matVecMul (N y) q)| ≤ e y) :
    |∑ y ∈ G, a y| ≤ C * C * matrixOperatorNorm (∑ y ∈ G, N y) + ∑ y ∈ G, e y := by
  let L : Mat d →ₗ[ℝ] ℝ :=
    { toFun := fun A => vecDot p (matVecMul A q)
      map_add' := fun A B => by
        change vecDot p (matVecMul (A + B) q) = _
        rw [add_matVecMul, vecDot_add_right]
      map_smul' := fun r A => by
        change vecDot p (matVecMul (r • A) q) = _
        rw [smul_matVecMul, vecDot_smul_right]
        rfl }
  have h1 : |c * L (∑ y ∈ G, N y)| ≤ C * C * matrixOperatorNorm (∑ y ∈ G, N y) := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans
      ((LocalBlock.localBlock_abs_matrixPairing_le _ p q).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hp hq (vecNorm_nonneg _) ((vecNorm_nonneg _).trans hp))
      (matrixOperatorNorm_nonneg _)
  have h2 : |(∑ y ∈ G, a y) - c * L (∑ y ∈ G, N y)| ≤ ∑ y ∈ G, e y := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum hb)
  exact (abs_le.mpr (by
    obtain ⟨hl,hu⟩ := abs_le.mp h1
    obtain ⟨hl',hu'⟩ := abs_le.mp h2
    constructor <;> linarith only [hl,hu,hl',hu']))

/-- The normalized contribution of one member of a group. -/
noncomputable def term (ν : Set.Ioi (0 : ℝ)) (m : ℤ) (s : ℝ)
    (χ φ : Vec d → ℝ) (f g : Vec d → Vec d) (y : Vec d) :=
  (ν.1 / s) * volumeAverage (cube y m) (weighted ((fun z => χ (z-y)) * φ) f g)

/-- A bound for the whole group, simultaneous in the normalized top data. -/
def GroupBound (ν : Set.Ioi (0 : ℝ)) (m h : ℤ) (ω : ShellSequence d) (β s t : ℝ)
    (χ : Vec d → ℝ) (G : Finset (Vec d)) (b : ℝ) : Prop :=
  let V := cube (0 : Vec d) (m+h+1)
  ∀ (φ : Vec d → ℝ) (f g : H1Function V) (F H : Vec d → Vec d),
    IsLocalPairingTest (m+h) (cube 0 (m+h)) φ →
    PairAt (coeff ν (m+h) false ω) (m+h) β t f F →
    PairAt (coeff ν (m+h) true ω) (m+h) β t g H →
    holderPairNorm (m+h) β t V f.toFun F ≤ 1 →
    holderPairNorm (m+h) β t V g.toFun H ≤ 1 →
    |∑ y ∈ G, term ν m s χ φ f.grad g.grad y| ≤ b

/-- Proposition 5.3, Step 4. The common slopes permit summation of the matrices
before taking the operator norm. -/
theorem group_bound [NeZero d] {hP : ShellLaw d γ cstar P} {x : Vec d}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hh : k+l+2 ≤ h)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hχ : isDirichletCellBump (m+0) B χ)
    (hG : IsGroup m k x G) (hV : cube x (m+k+l+1) ⊆ cube (0 : Vec d) (m+h+1))
    (hd : ∀ y ∈ G, CellData ν m ω β s χ y (N y) (K y) (X y))
    (hK : ∀ y ∈ G, 0 ≤ K y) (hD : ∀ y ∈ G, 0 ≤ D y)
    (ha : ∀ (adj : Bool) (f : H1Function (cube (0 : Vec d) (m+h+1))) (F : Vec d → Vec d),
      PairAt (coeff ν (m+h) adj ω) (m+h) β t f F →
      holderPairNorm (m+h) β t (cube 0 (m+h+1)) f.toFun F ≤ 1 →
      Approx hP ν m h ω β s C G D adj f F) :
    GroupBound ν m h ω β s t χ G (C * C * matrixOperatorNorm (∑ y ∈ G, N y) +
      ∑ y ∈ G, cost B ((2 * d + 1 : ℝ) * B * (3 : ℝ) ^ (-l)) (K y * C) (D y) (X y)) := by
  intro φ f g F H hφ hf hg hf' hg'
  have hy (y) (h : y ∈ G) := ((hG.2 y).mp h).2
  have hw := fun y h => (window_subset hk hl (hy y h)).trans hV
  obtain ⟨p,hp,hu⟩ := approx_controlled hd hK hw hf (ha false f F hf hf')
  obtain ⟨q,hq,hv⟩ := approx_controlled hd hK hw hg (ha true g H hg hg')
  apply sum_bound (abs_test hφ x) hp hq
  intro y h
  obtain ⟨u, hpu, hu, hfu⟩ := hu y h
  obtain ⟨v, hqv, hv, hgv⟩ := hv y h
  obtain ⟨hi, he⟩ := (hd y h).matrix p q u v hpu hqv
  obtain ⟨ht,hz⟩ := tests hk hl hh hB hχ hφ (hy y h)
  rw [he]
  exact cell_error (hd y h).scale hB (by positivity) (mul_nonneg (hK y h) hC)
    (hD y h) ht hz hu hv hfu hgv hi

end SpontaneousStochasticity.BlockExpansion.FirstMoment
