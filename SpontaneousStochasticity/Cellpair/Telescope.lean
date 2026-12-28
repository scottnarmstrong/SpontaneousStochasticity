module

public import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.StandardProjectionVector
public import Homogenization.Multiscale.NormalizedNorms
import Homogenization.Besov.Poincare.Projection

/-! # Triadic pairing via finite telescopes on the parent cube -/

public section

namespace SpontaneousStochasticity.Cellpair

open Homogenization MeasureTheory Filter
open scoped ENNReal Topology

private theorem cellpair_conj_two : cubeBesovConjExponent 2 = 2 := by
  have hsub : (2 : ℝ≥0∞) - 1 = 1 :=
    ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top one_add_one_eq_two.symm
  simp only [cubeBesovConjExponent, ENNReal.conjExponent, hsub, inv_one, one_add_one_eq_two]

private theorem pairing_finer_projection_left {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f g : Vec d → ℝ} (hf : MemLp f 2 (normalizedCubeMeasure Q)) (j k : ℕ) :
    cubeBesovPairing Q (cubeProjection Q (j + k) f) (cubeProjection Q j g) =
      cubeBesovPairing Q f (cubeProjection Q j g) := by
  have hint (u v : Vec d → ℝ)
      (hu : MemLp u 2 (normalizedCubeMeasure Q))
      (hv : MemLp v 2 (normalizedCubeMeasure Q)) :
      IntegrableOn (fun x => u x * v x) (cubeSet Q) volume :=
    integrableOn_of_integrable_normalizedCubeMeasure (Q := Q) (hu.integrable_mul hv)
  unfold cubeBesovPairing
  rw [cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j _
        (hint _ _ (cubeProjection_memLp Q _ 2 f) (cubeProjection_memLp Q _ 2 g)),
      cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j _
        (hint _ _ hf (cubeProjection_memLp Q _ 2 g))]
  dsimp only [descendantsAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro R hR
  have hc (v : Vec d → ℝ) :
      cubeAverage R (fun x => v x * cubeProjection Q j g x) =
        cubeAverage R v * cubeAverage R g := by
    calc
      _ = cubeAverage R (fun x => v x * cubeAverage R g) := by
        apply cubeAverage_congr_on_cubeSet
        intro x hx
        rw [cubeProjection_eq_cubeAverage_of_mem_descendantsAtDepth g hR hx]
      _ = _ := by
        simp only [cubeAverage_eq_integral_normalizedCubeMeasure, integral_mul_const]
  rw [hc, hc, cubeAverage_cubeProjection_add_eq_cubeAverage_of_mem_descendantsAtDepth_of_memLp
    f hR hf]

private theorem pairing_projection_increment {d : ℕ} (Q : Homogenization.TriadicCube d)
    {f g : Vec d → ℝ} (hf : MemLp f 2 (normalizedCubeMeasure Q)) (j : ℕ) :
    cubeBesovPairing Q f (cubeProjection Q (j + 1) g) -
        cubeBesovPairing Q f (cubeProjection Q j g) =
      cubeAverage Q (fun x => cubeProjection Q (j + 1) f x *
        (cubeProjection Q (j + 1) g x - cubeProjection Q j g x)) := by
  rw [← pairing_finer_projection_left Q hf (j + 1) 0,
    ← pairing_finer_projection_left Q hf j 1]
  unfold cubeBesovPairing
  simp only [Nat.add_zero, cubeAverage_eq_integral_normalizedCubeMeasure, mul_sub]
  rw [integral_sub
    (f := fun x => cubeProjection Q (j + 1) f x * cubeProjection Q (j + 1) g x)
    (g := fun x => cubeProjection Q (j + 1) f x * cubeProjection Q j g x)
    ((cubeProjection_memLp Q (j + 1) 2 f).integrable_mul
      (cubeProjection_memLp Q (j + 1) 2 g))
    ((cubeProjection_memLp Q (j + 1) 2 f).integrable_mul
      (cubeProjection_memLp Q j 2 g))]

private theorem tendsto_scalar_cellpair_telescope {d : ℕ}
    (Q : Homogenization.TriadicCube d) {f g : Vec d → ℝ}
    (hf : MemLp f 2 (normalizedCubeMeasure Q))
    (hg : MemLp g 2 (normalizedCubeMeasure Q)) :
    Tendsto (fun N => cubeBesovPairing Q (cubeProjection Q 0 f) (cubeProjection Q 0 g) +
      ∑ j ∈ Finset.range N, cubeAverage Q (fun x => cubeProjection Q (j + 1) f x *
        (cubeProjection Q (j + 1) g x - cubeProjection Q j g x))) atTop
      (𝓝 (cubeBesovPairing Q f g)) := by
  have hlim : Tendsto (fun N => cubeBesovPairing Q f (cubeProjection Q N g)) atTop
      (𝓝 (cubeBesovPairing Q f g)) := by
    have h := tendsto_cubeBesovPairing_projection_left_of_memLp Q 2 g f hg
      (by simpa only [cellpair_conj_two] using hf) (by norm_num) (by simp)
      (by simp [cellpair_conj_two])
    have h' : Tendsto (fun n => cubeBesovPairing Q (cubeProjection Q n g) f) atTop
        (𝓝 (cubeBesovPairing Q g f)) := (tendsto_add_atTop_iff_nat 1).mp h
    convert h' using 1
    · funext N
      unfold cubeBesovPairing
      apply cubeAverage_congr_on_cubeSet
      intro x _
      exact mul_comm (f x) (cubeProjection Q N g x)
    · congr 1
      unfold cubeBesovPairing
      apply cubeAverage_congr_on_cubeSet
      intro x _
      exact mul_comm (f x) (g x)
  apply hlim.congr
  intro N
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact (pairing_finer_projection_left Q hf 0 0).symm
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← pairing_projection_increment Q hf N]
    ring

/-- The normalized pairings in the finite telescopes converge to the
normalized pairing of the original fields. Depth zero is the whole cube. -/
theorem tendsto_cellpair_telescope {d : ℕ} (Q : Homogenization.TriadicCube d)
    {F G : Vec d → Vec d}
    (hF : MemLp F 2 (normalizedCubeMeasure Q))
    (hG : MemLp G 2 (normalizedCubeMeasure Q)) :
    Tendsto (fun N =>
      cubeAverage Q (fun x => vecDot (cubeProjectionVec Q 0 F x) (cubeProjectionVec Q 0 G x)) +
        ∑ j ∈ Finset.range N, cubeAverage Q (fun x => vecDot (cubeProjectionVec Q (j + 1) F x)
          (cubeProjectionVec Q (j + 1) G x - cubeProjectionVec Q j G x))) atTop
      (𝓝 (cubeAverage Q (fun x => vecDot (F x) (G x)))) := by
  let μ := normalizedCubeMeasure Q
  have hcoord (i : Fin d) := tendsto_scalar_cellpair_telescope Q (hF.eval i) (hG.eval i)
  have h := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => hcoord i)
  have hp (j : ℕ) (H : Vec d → Vec d) (i : Fin d) :
      MemLp (fun x => cubeProjectionVec Q j H x i) 2 μ :=
    cubeProjection_memLp Q j 2 (fun x => H x i)
  convert h using 1
  · funext N
    classical
    simp only [vecDot, Pi.sub_apply, cubeProjectionVec_apply, cubeBesovPairing,
      cubeAverage_eq_integral_normalizedCubeMeasure]
    rw [integral_finsetSum Finset.univ
      (f := fun i x => cubeProjection Q 0 (fun y => F y i) x *
        cubeProjection Q 0 (fun y => G y i) x)
      (fun i _ => (hp 0 F i).integrable_mul (hp 0 G i)),
      Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact integral_finsetSum Finset.univ
      (f := fun i x => cubeProjectionVec Q (j + 1) F x i *
        (cubeProjectionVec Q (j + 1) G x i - cubeProjectionVec Q j G x i))
      (fun i _ => (hp (j + 1) F i).integrable_mul ((hp (j + 1) G i).sub (hp j G i)))
  · simp only [vecDot, cubeBesovPairing, cubeAverage_eq_integral_normalizedCubeMeasure]
    congr 1
    exact integral_finsetSum Finset.univ (f := fun i x => F x i * G x i)
      (fun i _ => (hF.eval i).integrable_mul (hG.eval i))

end SpontaneousStochasticity.Cellpair
