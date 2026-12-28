module

public import SpontaneousStochasticity.BlockExpansion.PairingExpansion.Frozen
import Homogenization.Sobolev.PotentialSolenoidalL2

/-! # Bilinear expansion of the local quadratic term -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.PairingExpansion

open MeasureTheory Homogenization Grad Diffstat
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ c : ℝ} {P : ProbabilityMeasure (ShellSequence d)} {hP : ShellLaw d γ c P}

variable {m : ℤ} {B : ℝ} {ψ : Vec d → ℝ} {g k f : Vec d → Vec d}

private lemma integrand (hp : Test m B ψ)
    (hg : MemVectorL2 (box d m) g) (hk : MemVectorL2 (box d m) k) :
    Integrable (fun x => ψ x * vecDot (g x) (k x)) (volume.restrict (box d m)) :=
  (integrableOn_vecDot_of_memVectorL2 hg hk).bdd_mul
    hp.smooth.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hp.bound)

private lemma swap (v : ℝ) (ψ : Vec d → ℝ) (g k : Vec d → Vec d) :
    bracket m v ψ g k = bracket m v ψ k g := by
  unfold bracket
  simp_rw [vecDot_comm (g _) (k _)]

private lemma sub_left (hp : Test m B ψ) (v : ℝ)
    (hg : MemVectorL2 (box d m) g) (hf : MemVectorL2 (box d m) f)
    (hk : MemVectorL2 (box d m) k) :
    bracket m v ψ (g-f) k = bracket m v ψ g k - bracket m v ψ f k := by
  have he (x : Vec d) : ψ x * vecDot ((g-f) x) (k x) =
      ψ x * vecDot (g x) (k x) - ψ x * vecDot (f x) (k x) := by
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  unfold bracket volumeAverage
  simp_rw [he]
  rw [integral_sub (integrand hp hg hk) (integrand hp hf hk)]
  ring

private lemma sum_left (hp : Test m B ψ) (v : ℝ)
    (p : Vec d) (G : Fin d → Vec d → Vec d) (hg : ∀ i, MemVectorL2 (box d m) (G i))
    (hk : MemVectorL2 (box d m) k) :
    bracket m v ψ (fun x => ∑ i, p i • G i x) k = ∑ i, p i * bracket m v ψ (G i) k := by
  have he (x : Vec d) : ψ x * vecDot (∑ i, p i • G i x) (k x) =
      ∑ i, p i * (ψ x * vecDot (G i x) (k x)) := by
    simp only [vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  unfold bracket volumeAverage
  simp_rw [he]
  rw [integral_finsetSum (f := fun i x => p i * (ψ x * vecDot (G i x) (k x))) _
    (fun i _ => (integrand hp (hg i) hk).const_mul _)]
  simp_rw [integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma sum_both (hp : Test m B ψ) (v t : ℝ)
    (p : Vec d) (G H : Fin d → Vec d → Vec d) (hg : ∀ i, MemVectorL2 (box d m) (G i))
    (hh : ∀ i, MemVectorL2 (box d m) (H i)) :
    bracket m v ψ (fun x => ∑ i, p i • G i x) (fun x => ∑ j, (t * p j) • H j x) =
      t * ∑ i, ∑ j, (p i * p j) * bracket m v ψ (G i) (H j) := by
  have hk : MemVectorL2 (box d m) (fun x => ∑ j, (t * p j) • H j x) :=
    memLp_finsetSum (f := fun j x => (t * p j) • H j x) _ fun j _ => (hh j).const_smul (t * p j)
  rw [sum_left hp v p G hg hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [swap, sum_left hp v (fun j => t * p j) H hh (hg i), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [swap v ψ (H j)]
  ring

/-- Subtracting the frozen product leaves two difference-remainder
pairings minus the remainder-remainder pairing. -/
lemma split_product (hp : Test m B ψ) (v t : ℝ)
    (p : Vec d) (G H : Fin d → Vec d → Vec d) (hg : ∀ i, MemVectorL2 (box d m) (G i))
    (hh : ∀ i, MemVectorL2 (box d m) (H i)) {u w r l : Vec d → Vec d}
    (hu : MemVectorL2 (box d m) u) (hw : MemVectorL2 (box d m) w)
    (hr : MemVectorL2 (box d m) r) (hl : MemVectorL2 (box d m) l)
    (he : u-r = fun x => ∑ i, p i • G i x)
    (hf : w-l = fun x => ∑ j, (t * p j) • H j x) :
    bracket m v ψ u w - t * (∑ i, ∑ j, (p i * p j) * bracket m v ψ (G i) (H j)) =
      bracket m v ψ r w + bracket m v ψ u l - bracket m v ψ r l := by
  rw [← sum_both hp v t p G H hg hh, ← he, ← hf, swap v ψ (u-r),
    sub_left hp v hw hl (hu.sub hr), swap v ψ w (u-r), swap v ψ l (u-r),
    sub_left hp v hu hr hw, sub_left hp v hu hr hl]
  ring

end SpontaneousStochasticity.BlockExpansion.PairingExpansion
