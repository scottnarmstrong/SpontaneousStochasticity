module

public import SpontaneousStochasticity.Affine.Replacement
import SpontaneousStochasticity.Affine.NormTransport
import SpontaneousStochasticity.Affine.HarmonicDecay
import SpontaneousStochasticity.Affine.InnerEnergy
import SpontaneousStochasticity.Tiling.Index
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepTriangle
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorGeometry
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderResidue

/-!
# One-block centered affine excess decay

The (L^2) discrepancy from the harmonic replacement is paid on the
target cube with the normalized volume ratio. The harmonic part has
linear excess decay.
-/

public section

namespace SpontaneousStochasticity.Affine

open Homogenization Homogenization.Book MeasureTheory
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal

variable {d : ℕ}

private theorem origin_affine_memLp (k : ℤ) (c : ℝ) (g : Vec d) :
    MemLp (affineEval c g) 2 (volume.restrict (openCubeSet (originCube d k))) := by
  have hw : truncatedWindow (0 : Vec d) k k = openCubeSet (originCube d k) := by
    simp only [truncatedWindow, zero_add, Set.image_id', Set.inter_self]
  rw [← hw]
  exact memLp_affineEval_truncatedWindow 0 c g

private theorem origin_normalizedL2_le_of_subset {k m : ℤ} (hkm : k ≤ m)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (openCubeSet (originCube d m)))) :
    normalizedL2On (openCubeSet (originCube d k)) f ≤
      Real.rpow 3 ((((m - k : ℤ) : ℝ)) * ((d : ℝ) / 2)) *
        normalizedL2On (openCubeSet (originCube d m)) f := by
  have h := normalizedL2On_le_of_subset (openCubeSet_originCube_subset_of_le (d := d) hkm)
    (by rw [affine_origin_volume_toReal]; positivity)
    (by rw [affine_origin_volume_toReal]; positivity) hf.integrable_sq
  rw [affine_origin_volume_toReal, affine_origin_volume_toReal, ← div_pow,
    ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)] at h
  have he : Real.sqrt (((3 : ℝ) ^ (m - k)) ^ d) =
      Real.rpow 3 ((((m - k : ℤ) : ℝ)) * ((d : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((3 : ℝ) ^ (m - k)) d,
      ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rwa [he] at h

private theorem centered_affine_excess_transfer (j b : ℤ) (hb : 2 ≤ b)
    {u v : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (openCubeSet (originCube d j))))
    (hv : MemLp v 2 (volume.restrict (openCubeSet (originCube d (j - 1)))))
    {c : ℝ} {g : Vec d} (hmin : IsAffineMinimizer (openCubeSet (originCube d j)) u c g) :
    let S := openCubeSet (originCube d (j - b))
    let R := openCubeSet (originCube d (j - 1))
    let Q := openCubeSet (originCube d j)
    let δ := (3 : ℝ) ^ (-j) * normalizedL2On R (fun x => u x - v x)
    affineExcessScaled (j - b) S u ≤ affineExcessScaled (j - b) S v +
        Real.rpow 3 ((b : ℝ) + ((b : ℝ) - 1) * ((d : ℝ) / 2)) * δ ∧
      affineExcessScaled (j - 1) R v ≤
        (3 * Real.rpow 3 ((d : ℝ) / 2)) * affineExcessScaled j Q u + 3 * δ := by
  dsimp only
  let k := j - b
  let R := openCubeSet (originCube d (j - 1))
  let Q := openCubeSet (originCube d j)
  let S := openCubeSet (originCube d k)
  let f := fun x => u x - v x
  let δ := (3 : ℝ) ^ (-j) * normalizedL2On R f
  have hRS : S ⊆ R := openCubeSet_originCube_subset_of_le (by change j - b ≤ j - 1; omega)
  have hQR : R ⊆ Q := openCubeSet_originCube_subset_of_le (by omega)
  have huR := hu.mono_measure (Measure.restrict_mono hQR le_rfl)
  have hf : MemLp f 2 (volume.restrict R) := huR.sub hv
  constructor
  · have hs := affineExcessRaw_add_le_of_memLp
      (hv.mono_measure (Measure.restrict_mono hRS le_rfl))
      (hf.mono_measure (Measure.restrict_mono hRS le_rfl)) (origin_affine_memLp k)
    have hsum : (fun x => v x + f x) = u := by
      funext x
      show v x + (u x - v x) = u x
      ring
    rw [hsum] at hs
    have hr := origin_normalizedL2_le_of_subset (d := d) (k := k) (m := j - 1)
      (by change j - b ≤ j - 1; omega) hf
    have hdiff : ((j - 1 - k : ℤ) : ℝ) = (b : ℝ) - 1 := by
      dsimp only [k]
      push_cast
      ring
    rw [hdiff] at hr
    have h := mul_le_mul_of_nonneg_left (hs.trans (add_le_add_right hr _))
      (zpow_pos (by norm_num : (0 : ℝ) < 3) (-k)).le
    rw [mul_add] at h
    change affineExcessScaled k S u ≤ affineExcessScaled k S v + _
    refine h.trans_eq ?_
    congr 1
    change (3 : ℝ) ^ (-k) * (Real.rpow 3 (((b : ℝ) - 1) * ((d : ℝ) / 2)) *
      normalizedL2On R f) = _ * δ
    have hz : (3 : ℝ) ^ (-k) = 3 ^ b * 3 ^ (-j) := by
      rw [show -k = b + -j by dsimp [k]; omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    rw [hz]
    dsimp only [δ]
    have hbpow : (3 : ℝ) ^ b * Real.rpow 3 (((b : ℝ) - 1) * ((d : ℝ) / 2)) =
        Real.rpow 3 ((b : ℝ) + ((b : ℝ) - 1) * ((d : ℝ) / 2)) := by
      change _ = (3 : ℝ) ^ ((b : ℝ) + ((b : ℝ) - 1) * ((d : ℝ) / 2))
      rw [Real.rpow_add (by norm_num), Real.rpow_intCast]
      rfl
    rw [← hbpow]
    ring
  · let G := fun x => u x - affineEval c g x
    have hG : MemLp G 2 (volume.restrict Q) := hu.sub (origin_affine_memLp j c g)
    have hsub := origin_normalizedL2_le_of_subset (d := d) (k := j - 1) (m := j)
      (by omega) hG
    rw [show (j - (j - 1) : ℤ) = 1 by omega, Int.cast_one, one_mul] at hsub
    have htri := normalizedL2On_add_le (hG.mono_measure (Measure.restrict_mono hQR le_rfl)) hf.neg
    have hp : (fun x => G x + (-f) x) = fun x => v x - affineEval c g x := by
      funext x
      change (u x - affineEval c g x) + -(u x - v x) = _
      ring
    rw [hp] at htri
    change _ ≤ normalizedL2On R G + normalizedL2On R (fun x => -f x) at htri
    rw [normalizedL2On_neg] at htri
    have hraw := (affineExcessRaw_le_affineDistOn R v c g).trans
      (htri.trans (add_le_add_left hsub _))
    have h := mul_le_mul_of_nonneg_left hraw
      (zpow_pos (by norm_num : (0 : ℝ) < 3) (-(j - 1))).le
    change affineExcessScaled (j - 1) R v ≤ _
    refine h.trans_eq ?_
    unfold affineExcessScaled
    rw [← hmin]
    have hz : (3 : ℝ) ^ (-(j - 1)) = 3 * 3 ^ (-j) := by
      rw [show -(j - 1) = 1 + -j by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    rw [hz]
    change _ = (3 * _) * ((3 : ℝ) ^ (-j) * normalizedL2On Q G) +
      3 * ((3 : ℝ) ^ (-j) * normalizedL2On R f)
    ring

/-- At every positive reference value, the normalized affine excess and the inner energy obey
two inequalities on centered triadic cubes. -/
theorem exists_triadic_fixed_cutoff_affine_excess (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (a : Ch03.CoeffFamily d) (nu s₀ : ℝ), 0 < nu → 0 < s₀ →
      let Q := originCube d j
      let η := Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
      η ≤ 1 → ∀ (u : Ch03.CubeSolution Q a),
        (∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
          symmPart ((a.coeffOn Q).toCoeffField x) = nu • (1 : Mat d)) →
        ∀ {lam Lam : ℝ}, IsEllipticFieldOn lam Lam (openCubeSet Q) (a.coeffOn Q).toCoeffField →
        ∀ c g, IsAffineMinimizer (openCubeSet Q) u.toH1.toFun c g →
        ∀ b : ℤ, 2 ≤ b →
          let E := affineExcessScaled j (openCubeSet Q) u.toH1.toFun
          affineExcessScaled (j - b) (openCubeSet (originCube d (j - b))) u.toH1.toFun ≤
            C * (3 : ℝ) ^ (-b) * E +
              C * Real.rpow 3 ((1 + (d : ℝ) / 2) * (b : ℝ)) * η * (E + slopeMagnitude g) ∧
          (nu / s₀) * cubeAverage (originCube d (j - 1)) (fun x => vecNormSq (u.toH1.grad x)) ≤
            C * (E + slopeMagnitude g) ^ 2 := by
  obtain ⟨A, hA, hrep⟩ := exists_triadic_replacement_error d
  obtain ⟨B, hB, hdecay⟩ := exists_triadic_harmonic_excess_decay d
  obtain ⟨D, hD, henergy⟩ := exists_triadic_affine_inner_energy d
  let T : ℝ := 3 * Real.rpow 3 ((d : ℝ) / 2)
  let C := B * T + (3 * B + 1) * A + D
  have hT : 0 < T := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hBT : B * T ≤ C := by dsimp [C]; linarith only [mul_nonneg (by positivity : 0 ≤ 3 * B + 1) hA.le, hD]
  have hBA : (3 * B + 1) * A ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg hB.le hT.le, hD]
  have hDC : D ≤ C := le_add_of_nonneg_left
    (add_nonneg (mul_nonneg hB.le hT.le) (mul_nonneg (by positivity) hA.le))
  refine ⟨C, by positivity, ?_⟩
  intro j a nu s₀ hnu hs₀
  dsimp only
  intro hη u hs lam Lam ha c g hmin b hb
  let Q := originCube d j
  let R := originCube d (j - 1)
  let q := openCubeSet Q
  let r := openCubeSet R
  let η := Ch02.HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2) a (scalarMatrix s₀)
  let E := affineExcessScaled j q u.toH1.toFun
  let S := E + slopeMagnitude g
  let N := Real.rpow 3 ((1 + (d : ℝ) / 2) * (b : ℝ))
  let J := Real.rpow 3 ((b : ℝ) + ((b : ℝ) - 1) * ((d : ℝ) / 2))
  let p : ℝ := (3 : ℝ) ^ (-b)
  have hp : 0 ≤ p := (zpow_pos (by norm_num) _).le
  have hJ : 0 ≤ J := Real.rpow_nonneg (by norm_num) _
  have hN : 0 ≤ N := Real.rpow_nonneg (by norm_num) _
  have hE : 0 ≤ E := mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
  have hS : 0 ≤ S := add_nonneg hE (slopeMagnitude_nonneg _)
  have hidx := (Tiling.tiling_index_weights Q a ⟨s₀, hs₀⟩
    (by norm_num : (0 : ℝ) < 1 / 32)).2.2
  rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num] at hidx
  have hη0 : 0 ≤ η := (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg Q a (scalarMatrix s₀)
    (by norm_num : (0 : ℝ) < 1 / 16)).trans hidx
  have hchild := henergy j a nu s₀ hnu hs₀ hη u hs c g hmin
  refine ⟨?_, hchild.trans (mul_le_mul_of_nonneg_right hDC (sq_nonneg _))⟩
  obtain ⟨v, _, hv, _, _, hδ⟩ := hrep j a nu s₀ hnu hs₀ hη u hs ha c g hmin
  obtain ⟨V, hV, hVm, hVae⟩ :=
    exists_harmonicRepresentative_memLp (Ch02.cubeDomain R).isDomain.isOpen hv
  have hr : r = (Ch02.cubeDomain R : Set (Vec d)) := (Ch02.cubeDomain_coe R).symm
  have hVr : MemLp V 2 (volume.restrict r) := hVm.restrict _
  have hVr_harm : InnerProductSpace.HarmonicOnNhd (V ∘ toEuc.symm)
      ((toEuc : Vec d → EuclideanSpace ℝ (Fin d)) '' r) := by rwa [hr]
  have hVr_eq : V =ᵐ[volume.restrict r] v.toFun := by
    filter_upwards [ae_restrict_of_ae hVae, self_mem_ae_restrict (measurableSet_openCubeSet R)]
      with x hx hxR
    rw [hx, Set.indicator_of_mem (hr ▸ hxR)]
  have huq : MemLp u.toH1.toFun 2 (volume.restrict q) := u.toH1.memL2
  have hur := huq.mono_measure (Measure.restrict_mono
    (openCubeSet_originCube_subset_of_le (d := d) (by omega : j - 1 ≤ j)) le_rfl)
  let δ := (3 : ℝ) ^ (-j) * normalizedL2On r (fun x => u.toH1.toFun x - V x)
  have hδeq : normalizedL2On r (fun x => u.toH1.toFun x - V x) =
      normalizedL2On r (fun x => u.toH1.toFun x - v.toFun x) := by
    apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
    filter_upwards [hVr_eq] with x hx
    rw [hx]
  have hvLp : MemLp v.toFun 2 (volume.restrict r) := by rw [hr]; exact v.memL2
  have hδle : δ ≤ A * η * S := by
    dsimp only [δ]
    have hn : normalizedL2On r (fun x => u.toH1.toFun x - v.toFun x) =
        cubeLpNorm R 2 (fun x => u.toH1.toFun x - v.toFun x) :=
      affine_origin_normalizedL2_eq_cubeLpNorm (j - 1) (hur.sub hvLp)
    rw [hδeq, hn]
    exact hδ
  have hδ0 : 0 ≤ δ := mul_nonneg (zpow_pos (by norm_num) _).le (normalizedL2On_nonneg _ _)
  obtain ⟨htop, hinter⟩ := centered_affine_excess_transfer j b hb huq hVr hmin
  have hharm := hdecay j b hb V hVr_harm hVr
  have hcomp := hharm.trans (mul_le_mul_of_nonneg_left hinter (mul_nonneg hB.le hp))
  have hpN : p ≤ N := by
    change (3 : ℝ) ^ (-b) ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
    rw [← Real.rpow_intCast]
    have hb0 : 0 ≤ (b : ℝ) := by exact_mod_cast (show 0 ≤ b by omega)
    have hd0 : 0 ≤ (d : ℝ) / 2 := by positivity
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith only [hb0, mul_nonneg hb0 hd0]
  have hJN : J ≤ N := by
    change (3 : ℝ) ^ ((b : ℝ) + ((b : ℝ) - 1) * ((d : ℝ) / 2)) ≤
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  calc
    _ ≤ _ := htop
    _ ≤ (B * p) * (T * E + 3 * δ) + J * δ := add_le_add_left hcomp _
    _ = (B * T) * p * E + (3 * B) * (p * δ) + J * δ := by ring
    _ ≤ (B * T) * p * E + (3 * B) * (N * δ) + N * δ := by
      exact add_le_add (add_le_add_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpN hδ0) (by positivity)) _)
        (mul_le_mul_of_nonneg_right hJN hδ0)
    _ = (B * T) * p * E + (3 * B + 1) * N * δ := by ring
    _ ≤ C * p * E + (3 * B + 1) * N * (A * η * S) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBT hp) hE)
        (mul_le_mul_of_nonneg_left hδle (mul_nonneg (by positivity) hN))
    _ = C * p * E + ((3 * B + 1) * A) * N * η * S := by ring
    _ ≤ C * p * E + C * N * η * S :=
      add_le_add_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBA hN) hη0) hS) _

end SpontaneousStochasticity.Affine
