module

public import SpontaneousStochasticity.Fixed.CorrectorOscillation
public import SpontaneousStochasticity.Affine.OpenCubeApproximation
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-! # The Dirichlet part of the fixed-cutoff corrector error -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay

/-- Apply the landed affine Dirichlet estimate to the canonical solution
class, whose representative may differ on a null set. -/
theorem exists_fixed_dirichlet_corrector_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (n : ℤ) (a : CoeffField d)
      {ν s L : ℝ} (hν : 0 < ν) (_hs : 0 < s) (hL : ν ≤ L),
      let Q := openCube z ((3 : ℝ) ^ n)
      ∀ (ha : IsEllipticFieldOn ν L Q a),
        (∀ x ∈ Q, symmPart (a x) = ν • (1 : Mat d)) →
        ∀ e : Vec d, vecNormSq e = 1 →
          let η := Affine.openCubeAffineDefect hν hL ha s
          (3 : ℝ) ^ (-n) * normalizedL2On Q
            (fun x => Affine.affineDirichletValue hν ha e x - vecDot e x) ≤ C * η * (1 + η) := by
  obtain ⟨C, hC, h⟩ := Affine.exists_openCube_affine_corrector_decay d
  refine ⟨C, hC, ?_⟩
  intro z n a ν s L hν hs hL Q ha hsym e he η
  obtain ⟨l, u, hl, hle, htrace, hweak, hval⟩ := Affine.affine_dirichlet_value_has_lift hν ha e
  have hh := (h z n a ν s hν hs hν hL ha hsym u l e hle hweak htrace).2
  rw [he, Real.sqrt_one, mul_one] at hh
  rw [zpow_neg]
  refine Eq.trans_le ?_ hh
  congr 1
  apply Schauder.normalizedL2On_congr_ae
  filter_upwards [u.coeFn_toScalarL2] with x hx
  rw [← hval, hx, hl]

end SpontaneousStochasticity.Fixed
