module

public import SpontaneousStochasticity.Gridholder.Oscillation
public import Algsuperdiff.Section4.Provider.Regularity.StepThreeWindows
public import Algsuperdiff.Section4.Support.Events
public import Algsuperdiff.Section5.Support.CubeCarrier
import Homogenization.Book.Ch01.Theorems.NormScaling

/-! # Carrier and translation adapters for the finite-cutoff ABK estimates -/

public section

namespace SpontaneousStochasticity.Gridholder

open Homogenization Set
open SpontaneousStochasticity.Classical
open Algsuperdiff.Section4.Support (triadicLatticePoint normalizedL2On)
open Algsuperdiff.Section4.Provider.ExcessDecay (truncatedWindow)
open Algsuperdiff.Section4.Provider.Regularity (stepThreeWindow)
open Algsuperdiff.Section5.Support (cubeSetAt)
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato

variable {d : ℕ}

/-- The analytic cube in ABK's local Hölder statement equals the open cube used here. -/
theorem gridholder_cubeSetAt_eq_openCube (y : Vec d) (m : ℤ) :
    cubeSetAt y m = openCube y (3 ^ m) := by
  ext x
  rw [Algsuperdiff.Section5.Support.mem_cubeSetAt_iff_forall_coord]
  constructor
  · intro hx i _
    have hi := hx i
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩
  · intro hx i
    have hi := hx i (mem_univ i)
    exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

/-- The translated lattice used in Appendix B has the integer indices of ABK's endpoints. -/
theorem gridholder_mem_lattice_iff_exists_index (y z : Vec d) (n : ℤ) :
    z ∈ triadicLatticeAt y (3 ^ n) ↔ ∃ a : Fin d → ℤ, z = y + triadicLatticePoint n a := by
  classical
  constructor
  · intro hz
    have hh : ∀ i, ∃ a : ℤ, (z - y) i = (3 : ℝ) ^ n * (a : ℝ) := hz
    choose a ha using hh
    refine ⟨a, ?_⟩
    ext i
    have hi := ha i
    change z i - y i = (3 : ℝ) ^ n * (a i : ℝ) at hi
    change z i = y i + (3 : ℝ) ^ n * (a i : ℝ)
    linarith only [hi]
  · rintro ⟨a, rfl⟩ i
    exact ⟨a i, by rw [add_sub_cancel_left]; rfl⟩

/-- Translating the ABK window translates both the center and the clipping cube. -/
theorem gridholder_translate_stepThreeWindow (y z : Vec d) (m k : ℤ) :
    translateSet y (stepThreeWindow z m k) =
      truncatedOpenCube y (y + z) (3 ^ m) (3 ^ k) := by
  change translateSet y (cubeSetAt z k ∩ openCubeSet (originCube d m)) = _
  rw [translateSet_inter, Algsuperdiff.Section5.Support.cubeSetAt_eq_translateSet,
    translateSet_translateSet, add_comm z y,
    ← Algsuperdiff.Section5.Support.cubeSetAt_eq_translateSet,
    ← Algsuperdiff.Section5.Support.cubeSetAt_eq_translateSet, gridholder_cubeSetAt_eq_openCube,
    gridholder_cubeSetAt_eq_openCube, truncatedOpenCube]

/-- ABK's scalar oscillation on the recentered window reads as the normalized oscillation. -/
theorem gridholder_oscillation_translate_stepThreeWindow
    (y z : Vec d) (m k : ℤ) (u : Vec d → ℝ) :
    normalizedCubeOscillation (truncatedOpenCube y (y + z) (3 ^ m) (3 ^ k)) u =
      normalizedL2On (stepThreeWindow z m k)
        (fun x ↦ u (x + y) - volumeAverage (stepThreeWindow z m k) (fun w ↦ u (w + y))) := by
  rw [← gridholder_translate_stepThreeWindow, normalizedCubeOscillation]
  unfold normalizedL2On
  rw [Book.Ch01.volumeAverage_translateSet_eq_comp_addRight y _ u,
    Book.Ch01.volumeAverage_translateSet_eq_comp_addRight]

end SpontaneousStochasticity.Gridholder
