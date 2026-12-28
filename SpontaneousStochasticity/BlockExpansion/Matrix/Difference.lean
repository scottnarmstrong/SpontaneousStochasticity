module

public import SpontaneousStochasticity.BlockExpansion.Matrix.Control
public import SpontaneousStochasticity.BlockExpansion.Matrix.Defect
import SpontaneousStochasticity.BlockExpansion.Matrix.Smoothing
import SpontaneousStochasticity.BlockExpansion.Matrix.Basis
import SpontaneousStochasticity.Dirmean.HolderRepresentative
import SpontaneousStochasticity.BlockExpansion.Matrix.Spatial
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Dirmean.CorrectorEnergy
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The harmonic difference between stationary and affine-trace potentials -/

public section

namespace SpontaneousStochasticity.BlockExpansion.Matrix

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
open Interfaces.Dirmean Pairing
open scoped ENNReal

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section4.Provider.ExcessDecay

variable {m : ℤ} {ν s : Set.Ioi (0 : ℝ)} {b : Bool} {ω : ShellSequence d}
  {e : Vec d} {β : ℝ} {ζ : Vec d → ℝ}

private theorem from_pinned (g : Vec d → Vec d) (v : Vec d → ℝ)
    (h : ∀ N : ℕ+, Solves (coeff ν m b ω) (triadicCube d N) v g 0) :
    let Q := cube (0 : Vec d) (m+3)
    ∃ w : H1Function Q, w.toFun =ᵐ[volume.restrict Q] v ∧
      w.grad =ᵐ[volume.restrict Q] g ∧ IsDivFormWeakSolutionOn (coeff ν m b ω) Q w 0 := by
  intro Q
  let N : ℕ+ := ⟨(m+3).toNat+1, by omega⟩
  have hs : Q ⊆ triadicCube d N := by
    change Q ⊆ openCube 0 ((3 : ℝ) ^ (N : ℕ))
    rw [← zpow_natCast]
    exact Dirmean.dirichlet_openCube_mono 0 (by dsimp [N]; omega)
  obtain ⟨u,hf,hg,hw⟩ := h N
  exact ⟨u.restrict (Resolvent.killed_openCube_domain 0 _).isOpen hs,ae_restrict_of_ae_restrict_of_subset hs hf,ae_restrict_of_ae_restrict_of_subset hs hg,
    isDivFormWeakSolutionOn_restrict (Resolvent.killed_openCube_domain 0 _).isOpen hs hw⟩

private theorem restrict_solution (g : Vec d → Vec d) (v : Vec d → ℝ)
    (hv : Continuous v) (w : H1Function (cube (0 : Vec d) (m+3)))
    (hf : w.toFun =ᵐ[volume.restrict (cube (0 : Vec d) (m+3))] v)
    (hg : w.grad =ᵐ[volume.restrict (cube (0 : Vec d) (m+3))] g)
    (hw : IsDivFormWeakSolutionOn (coeff ν m b ω) _ w 0)
    {Y : ℝ} (hy : localSize m β ν s (cube (0 : Vec d) (m+5)) v g 0 ≤ ENNReal.ofReal Y) :
    let V := cube (0 : Vec d) (m+2)
    ∃ u : H1Function V, u.toFun = w.toFun ∧ u.grad =ᵐ[volume.restrict V] g ∧
      Controlled m 0 β s (coeff ν m b ω) u Y := by
  intro V
  have hs : V ⊆ cube (0 : Vec d) (m+3) := Dirmean.dirichlet_openCube_mono 0 (by omega)
  have h1 : cube (0 : Vec d) (m+1) ⊆ cube (0 : Vec d) (m+3) :=
    Dirmean.dirichlet_openCube_mono 0 (by omega)
  have h5 : cube (0 : Vec d) (m+1) ⊆ cube (0 : Vec d) (m+5) :=
    Dirmean.dirichlet_openCube_mono 0 (by omega)
  refine ⟨w.restrict (Resolvent.killed_openCube_domain 0 _).isOpen hs,rfl,ae_restrict_of_ae_restrict_of_subset hs hg,
    isDivFormWeakSolutionOn_restrict (Resolvent.killed_openCube_domain 0 _).isOpen hs hw,
    v,hv.continuousOn,ae_restrict_of_ae_restrict_of_subset h1 hf.symm,?_⟩
  refine le_trans ?_ ((le_add_left le_rfl).trans hy)
  rw [Dirmean.dirichlet_holderPairNorm_zero, Dirmean.dirichlet_holderPairNorm_zero]
  apply mul_le_mul_right
  unfold pairingHolderSeminormOn
  exact iSup_le fun x => iSup_le fun hx => le_iSup_of_le x (le_iSup_of_le (h5 hx)
    (iSup_le fun z => iSup_le fun hz => le_iSup_of_le z (le_iSup_of_le (h5 hz) le_rfl)))

private theorem energy_large (g : Vec d → Vec d)
    (w : H1Function (cube (0 : Vec d) (m+3)))
    (hg : w.grad =ᵐ[volume.restrict (cube (0 : Vec d) (m+3))] g)
    {Y : ℝ} (hy : energy ν s (cube (0 : Vec d) (m+5)) g ≤ ENNReal.ofReal Y) :
    energy ν s (cube (0 : Vec d) (m+3)) w.grad ≤
      ENNReal.ofReal (Real.sqrt ((9 : ℝ)^d) * Y) := by
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine le_trans ?_ ((energy_restrict ν s m g).trans (mul_le_mul_right hy _))
  apply mul_le_mul_right
  apply le_of_eq
  exact eLpNorm_congr_ae (Measure.ae_smul_measure
    (hg.mono fun _ h => congrArg HilbertVec.ofVec h) _)

/-- The three contributions to the centered oscillation in Proposition 5.3.
The first comes from smoothing, the second from the Dirichlet corrector and
the third from the deviation of the mollified gradient from the slope. -/
noncomputable abbrev errorSize (A F T D₃ D₂ Y Z : ℝ) :=
  2 * (A * D₃ * Y + F * D₂ * (1+D₂)) + T * Z

private theorem combine {r X Y Z U V : ℝ≥0∞} {A F T a b y z : ℝ}
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hT : 0 ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : U ≤ 2 * (r*X+r*Y) + ENNReal.ofReal T * Z)
    (hx : r*X ≤ ENNReal.ofReal (A*a) * V)
    (hv : V ≤ ENNReal.ofReal y)
    (hd : r*Y ≤ ENNReal.ofReal (F*b*(1+b)))
    (he : Z ≤ ENNReal.ofReal z) :
    U ≤ ENNReal.ofReal (errorSize A F T a b y z) := by
  unfold errorSize
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hT,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (mul_nonneg hA ha)]
  exact h.trans (add_le_add (mul_le_mul_right (add_le_add
    (hx.trans (mul_le_mul_right hv _)) hd) _) (mul_le_mul_right he _))

/-- The comparison is simultaneous in the choice of affine-trace representative. -/
theorem difference (hd : 2 ≤ d) (hζ : IsKernel ζ) :
    letI : NeZero d := ⟨by omega⟩
    ∃ A F T : ℝ, 0 < A ∧ 0 < F ∧ 0 < T ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (_hP : ShellLaw d γ cstar P)
      (ν s : Set.Ioi (0 : ℝ)) (m : ℤ) (b : Bool) (ω : ShellSequence d) (e : Vec d),
      vecNorm e = 1 → ∀ (β C M D Y Z : ℝ), 0 ≤ M → 0 ≤ Y → 0 ≤ Z →
      LocalBounds ζ m β ν s C M D 0 (coeff ν m b ω) →
      ∀ (g : Vec d → Vec d) (v : Vec d → ℝ), Continuous v →
      (∀ N : ℕ+, Solves (coeff ν m b ω) (triadicCube d N) v g 0) →
      localSize m β ν s (cube (0 : Vec d) (m+5)) v g 0 ≤ ENNReal.ofReal Y →
      spatialL2 (cube (0 : Vec d) (m+2)) (fun x => smooth ζ m g x - HilbertVec.ofVec e) ≤
        ENNReal.ofReal Z →
      let V := cube (0 : Vec d) (m+2)
      let E := M * errorSize A F T |err ν s m (m+3) b ω| |err ν s m (m+2) b ω|
        (Real.sqrt ((9 : ℝ)^d) * Y) Z
      ∃ u : H1Function V, u.grad =ᵐ[volume.restrict V] g ∧
        Controlled m 0 β s (coeff ν m b ω) u Y ∧
        ∀ w : H1Function V, isDirichletCellPotential V (coeff ν m b ω) e w →
          Controlled m 0 β s (coeff ν m b ω) (u-w) E := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A,hA,h₁⟩ := smoothing_error hd hζ
  obtain ⟨F,hF,h₂⟩ := affine_error d
  obtain ⟨T,hT,h₃⟩ := oscillation_difference d
  refine ⟨A,F,T,hA,hF,hT,?_⟩
  intro γ cstar P hP ν s m b ω e he β C M D Y Z hM hY hZ hloc g v hv hs hy hz V E
  obtain ⟨p,hp,hg,hw⟩ := from_pinned g v hs
  obtain ⟨u,hu,hug,huc⟩ := restrict_solution g v hv p hp hg hw hy
  refine ⟨u,hug,huc,fun w h => ?_⟩
  obtain ⟨_,ha⟩ := elliptic hP ν m (m+2) 0 ω b
  apply control_of_osc hloc hM (Dirmean.dirichlet_difference_harmonic ha huc.1 h.2)
  obtain ⟨l,hl,hl',_⟩ := h.1
  exact combine hA.le hF.le hT.le (abs_nonneg _) (abs_nonneg _) (by positivity) hZ
    (h₃ hζ m p u w l e g hu hg hl hl') (h₁ ν s m b ω p hw)
    (energy_large g p hg ((le_add_right le_rfl).trans hy)) (h₂ ν s m b ω e he w h) hz

end SpontaneousStochasticity.BlockExpansion.Matrix
