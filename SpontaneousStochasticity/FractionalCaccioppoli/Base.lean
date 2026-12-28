module

public import SpontaneousStochasticity.FractionalCaccioppoli.Diagonal
import Homogenization.Besov.Localization
import Homogenization.Besov.Negative
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.CoeffField
import Homogenization.PDE.EnergyIdentities

/-! # The rate base bound from an average of interior child patches -/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book Homogenization.Book.Ch03 MeasureTheory

private theorem caccOpenCube_eq_openCubeSet {d : ℕ} (Q : TriadicCube d) :
    openCube (cubeCenter Q) (cubeScaleFactor Q) = openCubeSet Q := by
  ext y
  change (∀ i ∈ (Set.univ : Set (Fin d)), _ < y i ∧ y i < _) ↔
    ∀ i, _ < y i ∧ y i < _
  simp only [Set.mem_univ, true_implies]
  exact forall_congr' fun i => by
    change (_ * _ - _ / 2 < y i ∧ y i < _ * _ + _ / 2) ↔
      ((_ - _) * _ < y i ∧ y i < (_ + _) * _)
    rw [sub_mul, add_mul, show (1 / 2 : ℝ) * cubeScaleFactor Q = cubeScaleFactor Q / 2 by ring]

private theorem caccChild_index_bound {d : ℕ} {m : ℤ} {R : TriadicCube d}
    (hR : R ∈ childCubes (originCube d (m - 1))) (i : Fin d) :
    |(R.index i : ℝ)| ≤ 1 := by
  obtain ⟨digits, rfl⟩ := mem_childCubes_iff.mp hR
  have hd : (digits i : ℕ) ≤ 2 := by omega
  have hd' : ((digits i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hd
  have hnonneg : (0 : ℝ) ≤ ((digits i : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [originCube, Pi.zero_apply, mul_zero, zero_add, Int.cast_sub, Int.cast_natCast,
    Int.cast_one, abs_le]
  exact ⟨by linarith only [hnonneg], by linarith only [hd']⟩

/-- Each child of the centered scale-((m-1)) cube has its triple patch
strictly inside the scale-(m) parent. -/
theorem caccChild_triple_subset {d : ℕ} {m : ℤ} {R : TriadicCube d}
    (hR : R ∈ childCubes (originCube d (m - 1))) :
    openCube (cubeCenter R) ((3 : ℝ) ^ (m - 1)) ⊆ openCubeSet (originCube d m) := by
  have hr : R.scale = m - 2 := by
    have hh := child_scale_of_mem_childCubes hR
    change R.scale = m - 1 - 1 at hh
    omega
  have hscale : cubeScaleFactor R = (3 : ℝ) ^ (m - 2) := by rw [cubeScaleFactor, hr]
  let r : ℝ := (3 : ℝ) ^ (m - 2)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have h1 : (3 : ℝ) ^ (m - 1) = 3 * r := by
    rw [show m - 1 = m - 2 + 1 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    simp [r, mul_comm]
  have h2 : (3 : ℝ) ^ m = 9 * r := by
    rw [show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num [r, mul_comm]
  intro y hy i
  have hyi := hy i (Set.mem_univ i)
  change cubeCenter R i - (3 : ℝ) ^ (m - 1) / 2 < y i ∧
    y i < cubeCenter R i + (3 : ℝ) ^ (m - 1) / 2 at hyi
  rw [h1] at hyi
  have hcenter : |cubeCenter R i| ≤ r := by
    change |(R.index i : ℝ) * cubeScaleFactor R| ≤ r
    rw [hscale, abs_mul, abs_of_pos hrpos]
    exact (mul_le_mul_of_nonneg_right (caccChild_index_bound hR i) hrpos.le).trans_eq (one_mul r)
  simp only [originCube, Pi.zero_apply, Int.cast_zero, cubeScaleFactor]
  change (((0 : ℝ) - 1 / 2) * (3 : ℝ) ^ m < y i) ∧
    y i < ((0 : ℝ) + 1 / 2) * (3 : ℝ) ^ m
  rw [h2]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hcenter
  exact ⟨by linarith only [hyi.1, hlo, hrpos], by linarith only [hyi.2, hhi, hrpos]⟩

private theorem caccEnergy_integrable {d : ℕ} {Q : TriadicCube d}
    (a : CoeffFamily d) (u : H1Function (openCubeSet Q)) :
    IntegrableOn (coefficientEnergyDensity (a.coeffOn Q).toCoeffField u.grad) (openCubeSet Q) := by
  let b := Internal.Ch02.BookCh02.pointwiseCoeffOn (Ch02.cubeDomain Q) (a.coeffOn Q)
  have hEll : IsEllipticFieldOn b.lam b.Lam (openCubeSet Q) b.toCoeffField := by
    simpa only [Ch02.cubeDomain_coe] using
      Internal.Ch02.BookCh02.pointwiseCoeffOn_isEllipticFieldOn (Ch02.cubeDomain Q) (a.coeffOn Q)
  have h := integrableOn_coefficientEnergyDensity_of_isEllipticFieldOn hEll u.grad_memVectorL2
  have hab : b.toCoeffField =ᵐ[volumeMeasureOn (openCubeSet Q)] (a.coeffOn Q).toCoeffField := by
    simpa only [Ch02.CoeffOn.AEEq, Ch02.cubeDomain_coe] using
      Internal.Ch02.BookCh02.pointwiseCoeffOn_ae_eq (Ch02.cubeDomain Q) (a.coeffOn Q)
  apply h.congr
  filter_upwards [hab] with x hx
  simp only [coefficientEnergyDensity, hx]

/-- At (s=t=1/4), the (3^d) child estimates average to the bound on the
centered cube one scale below the parent. The ellipticity factor has power four. -/
theorem fractionalCaccioppoli_quarter_average {d : ℕ} [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m : ℤ} {a : CoeffFamily d} {g : Vec d → Vec d}
        (u : ForcedCubeSolution (originCube d m) a g) {S : ℝ},
        0 < S →
        Legacy.ForceSobolevRegularity (originCube d m) (1 / 2) g →
        let Q := originCube d m
        let Z := Ch02.LambdaS Q (1 / 4) a / S + S / Ch02.lambdaS Q (1 / 4) a
        localizedCoeffEnergyValue (openCube 0 ((3 : ℝ) ^ (m - 1))) (a.coeffOn Q) u.toH1 / S ≤
          C * Z ^ 4 *
            (Real.rpow 3 (-2 * (m : ℝ)) *
                normalizedL2SqOnSet (openCubeSet Q)
                  (fun y => u.toH1.toFun y - integralAverage (openCubeSet Q) u.toH1.toFun) +
              (Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (1 / 2) g / S) ^ 2) := by
  obtain ⟨C, hC, h⟩ := fractionalCaccioppoli_diagonal (d := d) (1 / 4)
    (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro m a g u S hS hg Q Z
  let P := originCube d (m - 1)
  let e := coefficientEnergyDensity (a.coeffOn Q).toCoeffField u.toH1.grad
  let B := C * Z ^ 4 *
    (Real.rpow 3 (-2 * (m : ℝ)) * normalizedL2SqOnSet (openCubeSet Q)
      (fun y => u.toH1.toFun y - integralAverage (openCubeSet Q) u.toH1.toFun) +
      (Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (1 / 2) g / S) ^ 2)
  have hlpos : 0 < Ch02.lambdaS Q (1 / 4) a :=
    Ch02.lambdaSq_finite_pos Q a (by norm_num) (by norm_num)
  have hLpos : 0 < Ch02.LambdaS Q (1 / 4) a :=
    Ch02.LambdaSq_finite_pos Q a (by norm_num) (by norm_num)
  have hu : Ch02.LambdaS Q (1 / 4) a / S ≤ Z :=
    le_add_of_nonneg_right (div_nonneg hS.le hlpos.le)
  have hl : S / Ch02.lambdaS Q (1 / 4) a ≤ Z :=
    le_add_of_nonneg_left (div_nonneg hLpos.le hS.le)
  have he (R : TriadicCube d) (hR : R ∈ descendantsAtDepth P 1) : cubeAverage R e / S ≤ B := by
    rw [descendantsAtDepth_one] at hR
    have hscale : R.scale = m - 2 := by
      have hh := child_scale_of_mem_childCubes hR
      change R.scale = m - 1 - 1 at hh
      omega
    have hp : openCube (cubeCenter R) ((3 : ℝ) ^ (Q.scale - 1)) ⊆ openCubeSet Q :=
      caccChild_triple_subset hR
    have hi := h u hS hu hl hp (show Legacy.ForceSobolevRegularity Q (2 * (1 / 4)) g by
      rwa [show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num])
    have hcore : openCube (cubeCenter R) ((3 : ℝ) ^ (Q.scale - 2)) = openCubeSet R := by
      change openCube (cubeCenter R) ((3 : ℝ) ^ (m - 2)) = _
      rw [← hscale]
      exact caccOpenCube_eq_openCubeSet R
    rw [hcore] at hi
    have hpow : Real.rpow Z (2 * ((1 - 1 / 4) / (1 - 2 * (1 / 4))) + 1) = Z ^ 4 := by
      rw [show (2 * ((1 - 1 / 4) / (1 - 2 * (1 / 4))) + 1 : ℝ) = 4 by norm_num]
      exact Real.rpow_natCast Z 4
    rw [hpow] at hi
    rw [cubeAverage_eq_integralAverage_openCubeSet]
    change volumeAverage (openCubeSet R) e / S ≤ B
    unfold e coefficientEnergyDensity
    simpa only [show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num,
      localizedCoeffEnergyValue, normalizedSetAverage, B,
      Q, originCube] using hi
  have hP : openCube 0 ((3 : ℝ) ^ (m - 1)) = openCubeSet P := by
    have hc : cubeCenter P = 0 := by
      ext i
      simp [P, cubeCenter, originCube]
    rw [← caccOpenCube_eq_openCubeSet, hc]
    rfl
  have hsub : openCubeSet P ⊆ openCubeSet Q := by
    rw [← hP]
    have hR : P ∈ childCubes Q := by
      apply mem_childCubes_iff.mpr
      refine ⟨fun _ => 1, ?_⟩
      simp [P, Q, originCube]
      rfl
    rw [hP]
    exact openCubeSet_subset_of_mem_childCubes hR
  have hint : IntegrableOn e (cubeSet P) := by
    unfold IntegrableOn
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact (caccEnergy_integrable a u.toH1).mono_set hsub
  change localizedCoeffEnergyValue _ _ _ / S ≤ B
  rw [hP]
  change integralAverage (openCubeSet P) e / S ≤ B
  rw [← cubeAverage_eq_integralAverage_openCubeSet,
    cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn P 1 e hint, div_eq_mul_inv,
    mul_comm, ← descendantsAverage_mul_left]
  calc
    _ ≤ descendantsAverage P 1 (fun _ => B) :=
      descendantsAverage_le_descendantsAverage P 1 fun R hR => by
        simpa only [div_eq_mul_inv, mul_comm] using he R hR
    _ = _ := descendantsAverage_const ..

end SpontaneousStochasticity.FractionalCaccioppoli
