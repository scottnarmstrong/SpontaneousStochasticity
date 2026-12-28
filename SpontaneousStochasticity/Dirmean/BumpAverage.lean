module

public import SpontaneousStochasticity.Interfaces.Dirmean
import Homogenization.Geometry.Translation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Mean of a lattice partition bump -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Interfaces.Dirmean

private theorem dirichlet_lattice_tiles {d : ℕ} {a : ℝ} (ha : 0 < a) :
    let U : Set (Vec d) := Set.pi Set.univ (fun _ => Set.Ico 0 a)
    let shift : (Fin d → ℤ) → Vec d := fun l i => a * (l i : ℝ)
    let S := fun l => translateSet (shift l) U
    (∀ l, MeasurableSet (S l)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (⋃ l, S l) = Set.univ := by
  intro U shift S
  have hoff (l : Fin d → ℤ) (x : Vec d) :
      x ∈ S l ↔ ∀ i, 0 ≤ x i - a * (l i : ℝ) ∧ x i - a * (l i : ℝ) < a := by
    simp only [S, mem_translateSet_iff_sub_mem, U, Set.mem_pi, Set.mem_univ, true_implies,
      Pi.sub_apply, shift, Set.mem_Ico]
  have hfloor (x : Vec d) (l : Fin d → ℤ) :
      x ∈ S l ↔ ∀ i, ⌊x i / a⌋ = l i := by
    rw [hoff]
    apply forall_congr' fun i => ?_
    rw [Int.floor_eq_iff, le_div_iff₀ ha, div_lt_iff₀ ha]
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2, mul_comm a (l i : ℝ)]
  refine ⟨fun l => ?_, fun l k hlk => Set.disjoint_left.mpr ?_, ?_⟩
  · have hU : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    change MeasurableSet (translateSet (shift l) U)
    rw [← preimage_subRight_eq_translateSet]
    exact hU.preimage (measurable_id.sub_const (shift l))
  · intro x hx hx'
    exact hlk (funext fun i => ((hfloor x l).mp hx i).symm.trans ((hfloor x k).mp hx' i))
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr
      ⟨fun i => ⌊x i / a⌋, (hfloor x _).mpr fun _ => rfl⟩

private theorem dirichlet_bump_integral {d : ℕ} {a : ℝ} (ha : 0 < a)
    (ψ : Vec d → ℝ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hzero : ∀ x, x ∉ openCube 0 (2 * a) → ψ x = 0)
    (hp : ∀ x : Vec d, (∑' l : Fin d → ℤ, ψ (x - (fun i => a * (l i : ℝ)))) = 1) :
    ∫ x, ψ x = a ^ d := by
  classical
  let U : Set (Vec d) := Set.pi Set.univ (fun _ => Set.Ico 0 a)
  let shift : (Fin d → ℤ) → Vec d := fun l i => a * (l i : ℝ)
  let S := fun l => translateSet (shift l) U
  obtain ⟨hm, hd, hcover⟩ := dirichlet_lattice_tiles (d := d) ha
  change (∀ l, MeasurableSet (S l)) at hm
  change Pairwise (fun i j => Disjoint (S i) (S j)) at hd
  change (⋃ l, S l) = Set.univ at hcover
  have hsum : (∫ x, ψ x) = ∑' l, ∫ x in U, ψ (x - shift l) := by
    rw [← setIntegral_univ, ← hcover, integral_iUnion hm hd (hψ.integrable_of_hasCompactSupport hc).integrableOn]
    refine ((Equiv.neg (Fin d → ℤ)).tsum_eq _).symm.trans (tsum_congr fun l => ?_)
    have heq : shift (-l) = -shift l := by
      ext i
      simp only [shift, Pi.neg_apply, Int.cast_neg, mul_neg]
    change (∫ x in S (-l), ψ x) = _
    rw [show S (-l) = translateSet (-shift l) U from congrArg (fun z => translateSet z U) heq]
    simp only [sub_eq_add_neg, setIntegral_comp_addRight_translateSet]
  let F : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc 0 1)
  have hout (l : Fin d → ℤ) (hl : l ∉ F) (x : Vec d) (hx : x ∈ U) :
      ψ (x - shift l) = 0 := by
    apply hzero
    intro hy
    apply hl
    apply Fintype.mem_piFinset.mpr
    intro i
    have hxi := hx i (Set.mem_univ i)
    have hyi := hy i (Set.mem_univ i)
    change 0 ≤ x i ∧ x i < a at hxi
    change 0 - (2 * a) / 2 < x i - a * (l i : ℝ) ∧
      x i - a * (l i : ℝ) < 0 + (2 * a) / 2 at hyi
    rw [Finset.mem_Icc]
    constructor
    · by_contra! h
      have hh : (l i : ℝ) ≤ -1 := by exact_mod_cast (show l i ≤ -1 by omega)
      linarith only [hxi.1, hyi.2, mul_le_mul_of_nonneg_left hh ha.le]
    · by_contra! h
      have hh : (2 : ℝ) ≤ l i := by exact_mod_cast (show 2 ≤ l i by omega)
      linarith only [hxi.2, hyi.1, mul_le_mul_of_nonneg_left hh ha.le]
  have hconst (x : Vec d) (hx : x ∈ U) : (∑ l ∈ F, ψ (x - shift l)) = 1 := by
    exact (tsum_eq_sum (L := .unconditional _) (fun l hl => hout l hl x hx)).symm.trans (hp x)
  rw [hsum, tsum_eq_sum (L := .unconditional _) (fun l hl => setIntegral_eq_zero_of_forall_eq_zero (hout l hl)),
    ← integral_finsetSum]
  · rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      hconst, setIntegral_const, measureReal_def]
    have hvol : (volume U).toReal = a ^ d := by
      rw [Real.volume_pi_Ico_toReal (show (fun _ : Fin d => (0 : ℝ)) ≤ fun _ => a from fun _ => ha.le)]
      simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hvol, smul_eq_mul, mul_one]
  · intro l _
    have hcomp : IntegrableOn (ψ ∘ Homeomorph.addRight (-shift l)) U :=
      ((hψ.comp (Homeomorph.addRight (-shift l)).continuous).integrable_of_hasCompactSupport
        (hc.comp_homeomorph (Homeomorph.addRight (-shift l)))).integrableOn
    change IntegrableOn (fun x => ψ (x + -shift l)) U at hcomp
    change IntegrableOn (fun x => ψ (x - shift l)) U
    rw [show (fun x => ψ (x - shift l)) = fun x => ψ (x + -shift l) from
      funext fun x => congrArg ψ (sub_eq_add_neg x (shift l))]
    exact hcomp

/-- A nonnegative bump in the lattice partition has the prescribed
normalized cube average. -/
theorem dirichlet_cell_bump_average {d : ℕ} {j : ℤ} {C : ℝ} {ψ : Vec d → ℝ}
    (h : isDirichletCellBump j C ψ) :
    volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ j)) ψ = (3 : ℝ) ^ (-(d : ℤ)) := by
  obtain ⟨hs, hc, hsub, _, hpart, _⟩ := h
  let a := (3 : ℝ) ^ (j - 1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hj : (3 : ℝ) ^ j = 3 * a := by
    dsimp only [a]
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    ring
  have hzero (x : Vec d) (hx : x ∉ openCube 0 (2 * a)) : ψ x = 0 := by
    apply Function.notMem_support.mp
    intro hm
    have h := hsub (subset_tsupport _ hm)
    rw [hj, show (2 / 3 : ℝ) * (3 * a) = 2 * a by ring] at h
    exact hx h
  have hi := dirichlet_bump_integral ha ψ hs.continuous hc hzero hpart
  let Q := openCube (0 : Vec d) ((3 : ℝ) ^ j)
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hQzero (x : Vec d) (hx : x ∈ Qᶜ) : ψ x = 0 := by
    apply hzero
    intro hh
    apply hx
    intro i hi
    have hhi := hh i hi
    change 0 - (2 * a) / 2 < x i ∧ x i < 0 + (2 * a) / 2 at hhi
    change (0 : ℝ) - (3 : ℝ) ^ j / 2 < x i ∧ x i < 0 + (3 : ℝ) ^ j / 2
    rw [hj]
    constructor <;> linarith only [hhi.1, hhi.2, ha]
  have hint : (∫ x in Q, ψ x) = ∫ x, ψ x := by
    have he := integral_add_compl (μ := volume) hQ (hs.continuous.integrable_of_hasCompactSupport hc)
    rw [setIntegral_eq_zero_of_forall_eq_zero hQzero, add_zero] at he
    exact he
  have hvol : (volume Q).toReal = ((3 : ℝ) ^ j) ^ d := by
    change (volume (Set.pi Set.univ (fun _ : Fin d =>
      Set.Ioo (0 - (3 : ℝ) ^ j / 2) (0 + (3 : ℝ) ^ j / 2)))).toReal = _
    have hp : (0 : ℝ) ≤ (3 : ℝ) ^ j := by positivity
    have hb : (0 : ℝ) - (3 : ℝ) ^ j / 2 ≤ 0 + (3 : ℝ) ^ j / 2 := by linarith only [hp]
    rw [Real.volume_pi_Ioo_toReal (fun _ => hb)]
    simp only [zero_add, zero_sub, sub_neg_eq_add, add_halves, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  change ((volume Q).toReal)⁻¹ * (∫ x in Q, ψ x) = _
  rw [hint, hi, hvol, hj, mul_pow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),
    mul_one, zpow_neg, zpow_natCast]

end SpontaneousStochasticity.Dirmean
