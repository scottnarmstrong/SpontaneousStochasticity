module

public import SpontaneousStochasticity.Blocks.FieldClass
public import Homogenization.Geometry.CubeMeasure
import Mathlib.Probability.Independence.Basic

/-! # Independence of restrictions within a fixed-cutoff residue class -/

public section

namespace SpontaneousStochasticity.Defect

open Homogenization MeasureTheory ProbabilityTheory
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)

/-- The residue colors used above the cutoff scale. -/
abbrev FiniteCutoffColor (d : ℕ) := Fin d → Fin (Nat.ceil (Real.sqrt (d : ℝ)) + 1)

/-- Coordinatewise residues of the tile index, with period `⌈√d⌉ + 1`. -/
@[expose] noncomputable def finiteCutoffColor {d : ℕ} (Q : TriadicCube d) :
    FiniteCutoffColor d := fun i =>
  ⟨(Q.index i % ((Nat.ceil (Real.sqrt (d : ℝ)) + 1 : ℕ) : ℤ)).toNat, by
    let p : ℕ := Nat.ceil (Real.sqrt (d : ℝ)) + 1
    have hp : (0 : ℤ) < (p : ℤ) := by dsimp [p]; positivity
    exact (Int.toNat_lt (Int.emod_nonneg _ hp.ne')).2 (Int.emod_lt_of_pos _ hp)⟩

private theorem fc_residue_ordered_gap {d : ℕ} {R S : TriadicCube d} {i : Fin d}
    (hc : finiteCutoffColor R = finiteCutoffColor S) (hi : R.index i < S.index i) :
    R.index i + ((Nat.ceil (Real.sqrt (d : ℝ)) + 1 : ℕ) : ℤ) ≤ S.index i := by
  let p : ℕ := Nat.ceil (Real.sqrt (d : ℝ)) + 1
  have hp : (0 : ℤ) < (p : ℤ) := by dsimp [p]; positivity
  have he : (R.index i % (p : ℤ)).toNat = (S.index i % (p : ℤ)).toNat :=
    congrArg (fun c : FiniteCutoffColor d => (c i).val) hc
  have hmod : R.index i ≡ S.index i [ZMOD (p : ℤ)] := by
    change R.index i % (p : ℤ) = S.index i % (p : ℤ)
    have he' := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa only [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')] using he'
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp hmod
  have hprod : 0 < (p : ℤ) * j := hj ▸ sub_pos.mpr hi
  have hjpos : 1 ≤ j := by
    have hj0 := pos_of_mul_pos_right hprod hp.le
    omega
  have hgap := mul_le_mul_of_nonneg_left hjpos hp.le
  rw [mul_one, ← hj] at hgap
  change R.index i + (p : ℤ) ≤ S.index i
  omega

private theorem fc_distance_of_ordered_index {d : ℕ} {R S : TriadicCube d} {t : ℤ}
    (hR : R.scale = t) (hS : S.scale = t)
    (hc : finiteCutoffColor R = finiteCutoffColor S) {i : Fin d}
    (hi : R.index i < S.index i) {x y : Vec d} (hx : x ∈ cubeSet R) (hy : y ∈ cubeSet S) :
    Real.sqrt (d : ℝ) * (3 : ℝ) ^ t ≤ (y - x) i := by
  have hxR := (hx i).2
  have hyS := (hy i).1
  rw [cubeScaleFactor, hR] at hxR
  rw [cubeScaleFactor, hS] at hyS
  have hgap := fc_residue_ordered_gap hc hi
  have hg' : (R.index i : ℝ) + ((Nat.ceil (Real.sqrt (d : ℝ)) + 1 : ℕ) : ℝ) ≤
      (S.index i : ℝ) := by exact_mod_cast hgap
  have hg : (R.index i : ℝ) + (Nat.ceil (Real.sqrt (d : ℝ)) : ℝ) + 1 ≤
      (S.index i : ℝ) := by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hg'

  have hh : (R.index i : ℝ) + Real.sqrt (d : ℝ) + 1 ≤ (S.index i : ℝ) := by
    linarith only [hg, Nat.le_ceil (Real.sqrt (d : ℝ))]
  have hscale : 0 ≤ (3 : ℝ) ^ t := by positivity
  have hmul := mul_le_mul_of_nonneg_left hh hscale
  simp only [Pi.sub_apply]
  linarith only [hxR, hyS, hmul]

/-- At every tile scale at least the cutoff, distinct tiles of one color
are separated by at least the range in the Euclidean metric. -/
theorem finiteCutoff_color_separated {d : ℕ} {R S : TriadicCube d} {r t : ℤ}
    (hrt : r ≤ t) (hR : R.scale = t) (hS : S.scale = t) (hne : R ≠ S)
    (hc : finiteCutoffColor R = finiteCutoffColor S)
    {x y : Vec d} (hx : x ∈ cubeSet R) (hy : y ∈ cubeSet S) :
    Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y) := by
  have hindex : ∃ i, R.index i ≠ S.index i := by
    by_contra! h
    apply hne
    cases R
    cases S
    congr
    · exact hR.trans hS.symm
    · exact funext h
  have hr : Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ Real.sqrt (d : ℝ) * (3 : ℝ) ^ t :=
    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hrt) (Real.sqrt_nonneg _)
  obtain ⟨i, hi⟩ := hindex
  have hcoord (v : Vec d) : |v i| ≤ vecNorm v := by
    apply le_of_sq_le_sq _ (vecNorm_nonneg _)
    rw [sq_abs, vecNorm_sq_eq_vecNormSq]
    exact sq_apply_le_vecNormSq v i
  apply hr.trans
  rcases lt_or_gt_of_ne hi with hi | hi
  · have h := (fc_distance_of_ordered_index hR hS hc hi hx hy).trans (le_abs_self _)
    have he : |(y - x) i| = |(x - y) i| := by simp only [Pi.sub_apply, abs_sub_comm]
    exact (h.trans_eq he).trans (hcoord _)
  · exact (fc_distance_of_ordered_index hS hR hc.symm hi hy hx).trans
      ((le_abs_self _).trans (hcoord _))

private theorem fc_restrictionSigma_mono {d : ℕ} (κ : ShellSequence d → Vec d → Mat d)
    {U V : Set (Vec d)} (hUV : U ⊆ V) :
    Blocks.skewRestrictionSigma κ U ≤ Blocks.skewRestrictionSigma κ V := by
  let restrict : (V → Mat d) → U → Mat d := fun f x => f ⟨x.1, hUV x.2⟩
  have h : Measurable restrict := Measurable.of_eval fun _ => measurable_pi_apply _
  exact Measurable.comap_le (show @Measurable _ _ (Blocks.skewRestrictionSigma κ V)
    MeasurableSpace.pi (fun (ω : ShellSequence d) (x : U) => κ ω x.1) from
    h.comp (comap_measurable _))

/-- Finite-range independence against unions gives joint independence of
local observables on all the tiles in one residue class. -/
theorem finiteCutoff_color_iIndepFun {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → Vec d → Mat d} {r t : ℤ}
    (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r))
    (hrt : r ≤ t) (c : FiniteCutoffColor d)
    {ι : Type*} (T : ι → TriadicCube d) (hT : Function.Injective T)
    (hscale : ∀ i, (T i).scale = t) (hcolor : ∀ i, finiteCutoffColor (T i) = c)
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (X : ∀ i, ShellSequence d → β i)
    (hX : ∀ i, @Measurable _ _ (Blocks.skewRestrictionSigma κ (cubeSet (T i))) _ (X i)) :
    iIndepFun X P.toMeasure := by
  classical
  rw [iIndepFun_iff_iIndep]
  apply iIndep_of_iIndep_of_le (m₂ := fun i => Blocks.skewRestrictionSigma κ (cubeSet (T i)))
  · rw [iIndep_iff]
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let U := ⋃ j ∈ s, cubeSet (T j)
      have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun j _ => measurableSet_cubeSet _
      have hsep : ∀ x ∈ cubeSet (T i), ∀ y ∈ U,
          Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y) := by
        intro x hx y hy
        obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
        have hn : i ≠ j := fun h => hi (h ▸ hj)
        exact finiteCutoff_color_separated hrt (hscale i) (hscale j)
          (fun he => hn (hT he)) ((hcolor i).trans (hcolor j).symm) hx hyj
      have hmeas : @MeasurableSet _ (Blocks.skewRestrictionSigma κ U) (⋂ j ∈ s, f j) := by
        apply Finset.measurableSet_biInter
        intro j hj
        have hsub : cubeSet (T j) ⊆ U := fun _ hx => Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩
        exact fc_restrictionSigma_mono κ hsub _ (hf j (Finset.mem_insert_of_mem hj))
      have hind := hκ.2.2.2.2.2.2.2 _ _ (measurableSet_cubeSet _) hU hsep
      have hprod := (Indep_iff _ _ _).1 hind (f i) (⋂ j ∈ s, f j)
        (hf i (Finset.mem_insert_self _ _)) hmeas
      rw [Finset.set_biInter_insert, hprod, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        Finset.prod_insert hi]
  · exact fun i => (hX i).comap_le

end SpontaneousStochasticity.Defect
