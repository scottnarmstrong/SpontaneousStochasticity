module

public import SpontaneousStochasticity.Interfaces.Blocksetup

/-! # The block coefficients and local gauges -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Interfaces.Blocksetup Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support

/-- The neutral and signed block coefficients. -/
theorem sensitivityBlockBlockStmt_cond : sensitivityBlockBlockStmt := by
  intro d cstar hd _hc
  dsimp only
  intro Creg _hreg K1 cH _henergy gamma _hgamma P hP ν m c1 h0 hblock hg ω x
  obtain ⟨_, _, _, hh, hh0, hhquarter⟩ := hblock
  exact ⟨by rw [one_div], rfl, rfl,
    Blocks.neutralBlockCoefficient_eq_normalized P hP ν hg m (Blocks.blockWidth c1 gamma) h0 ω x,
    rfl, rfl,
    Blocks.positiveBlockCoefficient_eq_cutoff hg ν.1 m (Blocks.blockWidth c1 gamma) h0
      (by omega) (by omega) ω x⟩

/-- The normalized scaled derivative gauge. -/
theorem forcingHolderGaugeStmt_cond : forcingHolderGaugeStmt := by
  intro d m j _hm _hj z σ _hσ
  dsimp only
  intro H _hH _hskew
  rfl

/-- The inverse coarse ellipticity at scale `ℓ`, normalized by the cutoff diffusivity. -/
noncomputable abbrev blockInverseEllipticity {d : ℕ} (ℓ : ℤ) (σ : ℝ)
    (a : Homogenization.Book.Ch02.TriadicCoeffFamily d) : ℝ :=
  σ * (Homogenization.Book.Ch02.lambdaSq (originCube d ℓ) (1 / 4) (.finite 2) a)⁻¹

end SpontaneousStochasticity.Blocksetup
