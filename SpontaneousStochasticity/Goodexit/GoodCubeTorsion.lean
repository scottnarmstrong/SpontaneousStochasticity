module

public import SpontaneousStochasticity.Goodexit.Admissible
public import SpontaneousStochasticity.Goodexit.FullSample
public import Algsuperdiff.Section5.Support.LengthTimeScale
public import Algsuperdiff.Section5.Support.PercolationScale
import SpontaneousStochasticity.ABKHomogenization.Gauge
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section5.Provider.ExitTimeCutoffLimitTailData
import Algsuperdiff.Section5.Support.SmallGammaRpow
import Algsuperdiff.Frozen.Section3.InductionBounds

/-!
# Torsion comparison on a good cube

The ABK exit-time comparison is deterministic on the local good-cube event.
The anchored gauge gives the same zero-trace equation, and continuity extends
the lower bound to the closed middle third.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MeasureTheory Set
open DivergenceFormProcess.Form Algsuperdiff.Section3
open Algsuperdiff.Section5 Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open scoped ENNReal

variable {d : ℕ}

private theorem exit_cubeSetAt_eq_openCube (y : Vec d) (n : ℤ) :
    cubeSetAt y n = openCube y ((3 : ℝ) ^ n) := by
  rw [cubeSetAt_eq_ball, SpontaneousStochasticity.Classical.openCube_eq_supBall
    y (zpow_pos (by norm_num) n)]
  congr 1
  ring

/-- The closed middle third lies inside its open outer cube. -/
theorem exit_closed_middle_subset (y : Vec d) (n : ℤ) :
    closure (openCube y ((3 : ℝ) ^ (n - 1))) ⊆ openCube y ((3 : ℝ) ^ n) := by
  rw [← exit_cubeSetAt_eq_openCube, ← exit_cubeSetAt_eq_openCube, cubeSetAt_eq_ball,
    cubeSetAt_eq_ball, closure_ball]
  · apply Metric.closedBall_subset_ball
    have hr : 0 < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    linarith only [hr]
  · positivity

private theorem exit_torsion_rep_has_data [NeZero d] (M : ABKModel d)
    (hg : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) (j : OmegaReg d M.gamma)
    (y : Vec d) (n : ℤ) (i : Fin d) :
    let ω := exitFullSampleOfOmegaReg ⟨hg.1, by linarith only [hg.2]⟩ j
    let Q := openCube y ((3 : ℝ) ^ n)
    let w := cubeExitTorsion M.shellPrefix.dimension hg j M.nu_pos y n
    ∃ (u : H1Function (cubeSetAt y n)) (v : Vec d → ℝ),
      IsCubeStreamExitTimeData M n ω i y u v ∧
        ∀ x : closure Q, v x.1 = w x := by
  classical
  intro ω Q w
  let v (x : Vec d) : ℝ := if hx : x ∈ closure Q then w ⟨x, hx⟩ else 0
  have hv (x : closure Q) : v x.1 = w x := dite_eq_left x.2
  have hvc : ContinuousOn v (closure Q) := continuousOn_iff_continuous_domRestrict.2
    (w.continuous.congr fun x => (hv x).symm)
  obtain ⟨_, u, hu, hrep⟩ := cubeExitTorsion_spec M.shellPrefix.dimension hg j M.nu_pos y n
  have hae : v =ᵐ[volume.restrict Q] u.toH1Function.toFun := by
    filter_upwards [hrep, ae_restrict_mem (Resolvent.killed_openCube_domain y _).isOpen.measurableSet] with x hx hxQ
    exact (hv ⟨x, subset_closure hxQ⟩).trans (hx (subset_closure hxQ)).symm
  have hex : ∃ u : H10Function Q,
      IsScalarForcedWeakSolution (fun x => M.nu • (1 : Mat d) + anchoredStream hg j x)
        Q (fun _ => 1) u.toH1Function ∧ v =ᵐ[volume.restrict Q] u.toH1Function.toFun :=
    ⟨u, hu, hae⟩
  have hcube : Q = cubeSetAt y n := (exit_cubeSetAt_eq_openCube y n).symm
  rw [hcube] at hex hvc
  obtain ⟨u', hu', hae'⟩ := hex
  have hweak := (isDivFormWeakSolutionOn_linearAxisDatum_iff i).2
    (fun a => by simpa only [one_mul] using hu'.2 a)
  have hstream := (ABKHomogenization.anchoredStream_weakSolution_iff_abk hg ω j.2 M.nu
    u'.toH1Function (linearAxisDatum i)).1 hweak
  obtain ⟨_, _, hdata⟩ := hasCubeStreamExitTimeData M n ω i y
  exact ⟨u'.toH1Function, v, ⟨⟨⟨u', fun _ => rfl, fun _ => rfl⟩, hstream⟩,
    ⟨hae', hvc.mono subset_closure⟩, hdata.2.2⟩, hv⟩

/-- On the regular event, an ABK good cube has uniformly bounded torsion
and a uniform positive lower bound on its closed middle third at the fixed
small accuracy. -/
theorem exit_torsion_bounds_on_good_cube (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : 0 < cstar) (Creg : ℝ) (hCreg : 0 < Creg) :
    ∃ gamma0 Cinj C eps0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < Cinj ∧ 0 < C ∧
      eps0 ∈ Ioc (0 : ℝ) (1 / 4) ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar →
      ∀ (hg : 0 < M.gamma ∧ M.gamma ≤ 1 / 32), M.gamma ≤ gamma0 →
      ∀ (j : OmegaReg d M.gamma) (negative : Bool) (n : ℤ) (y : Vec d),
        let j' := if negative then Gauge.negateOmegaReg j else j
        Gauge.cutoffSampleOfOmegaReg hg.1 j' ∈ qEvent M Creg Cinj n y eps0 →
        let Q := openCube y ((3 : ℝ) ^ n)
        let w := cubeExitTorsion M.shellPrefix.dimension hg j' M.nu_pos y n
        (∀ (x : Vec d) (hx : x ∈ Q), w ⟨x, subset_closure hx⟩ ≤ C * lengthTimeScale M.nu cstar M.gamma ((3 : ℝ) ^ n)) ∧
          ∀ (x : Vec d) (hx : x ∈ closure (openCube y ((3 : ℝ) ^ (n - 1)))),
            C⁻¹ * lengthTimeScale M.nu cstar M.gamma ((3 : ℝ) ^ n) ≤
              w ⟨x, subset_closure (exit_closed_middle_subset y n hx)⟩ := by
  obtain ⟨ga, Cinj, C, c, hga, hCinj, hC, hc, hmain⟩ :=
    exit_time_bounds_on_good_cube_stream d hd cstar hcstar Creg hCreg
  obtain ⟨Cind, hCind, hind⟩ := Algsuperdiff.Frozen.Section3.induction_bounds d
  let A := Cind * cstar⁻¹ ^ (2 : ℕ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨gs, hgs, hsmall⟩ := exists_sqrt_mul_abs_log_rpow_le hA
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2)
  let gi := Cind⁻¹ ^ (10 : ℕ) * cstar ^ (10 : ℕ)
  have hgi : 0 < gi := by dsimp only [gi]; positivity
  let g0 := min (min ga gi) (min gs (1 / 32))
  have hg0pos : 0 < g0 := lt_min (lt_min hga hgi) (lt_min hgs (by norm_num))
  let eps0 := min c (1 / 4)
  have heps : eps0 ∈ Ioc (0 : ℝ) (1 / 4) := ⟨lt_min hc (by norm_num), min_le_right _ _⟩
  refine ⟨g0, Cinj, 2 * C, eps0, hg0pos, (min_le_right _ _).trans (min_le_right _ _),
    hCinj, by positivity, heps, ?_⟩
  intro M hcs hg hg0 j negative n y j' hgood Q w
  let i : Fin d := ⟨0, (by omega)⟩
  let ω := exitFullSampleOfOmegaReg ⟨hg.1, by linarith only [hg.2]⟩ j'
  obtain ⟨u, v, ⟨hu, hv, family, familyRep, b, bRep, hf, hfRep, hb, hbRep⟩, hrep⟩ :=
    exit_torsion_rep_has_data M hg j' y n i
  have hgood' : ω.1 ∈ qEvent M Creg Cinj n y eps0 := hgood
  have hgale := hg0.trans ((min_le_left _ _).trans (min_le_left ga gi))
  have hgile := hg0.trans ((min_le_left _ _).trans (min_le_right ga gi))
  have hgsle := hg0.trans ((min_le_right _ _).trans (min_le_left gs (1 / 32)))
  have hs : A * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 2 := by
    simpa only [Real.rpow_eq_pow, Real.rpow_one, mul_assoc] using hsmall M.gamma hg.1 hgsle
  have hp := (hind M (by simpa only [hcs] using hgile)).2 n
  rw [hcs, ← effectiveDiffusivity_three_zpow] at hp
  have htime := lengthTimeScale_le_two_mul_exitTimeScale M n hs hp
  have htime' := exitTimeScale_le_three_halves_mul_lengthTimeScale M n hs hp
  have hT : 0 ≤ lengthTimeScale M.nu cstar M.gamma ((3 : ℝ) ^ n) := by
    unfold lengthTimeScale
    exact div_nonneg (sq_nonneg _) (effectiveDiffusivity_nonneg _ _ _ _)
  obtain ⟨hupper, hlower⟩ := hmain M hcs hgale eps0 heps
    n y i ω hgood' family familyRep b bRep u v hf hfRep hb hbRep hu hv
  constructor
  · intro x hx
    rw [← hrep ⟨x, subset_closure hx⟩]
    refine (hupper x (by rwa [exit_cubeSetAt_eq_openCube])).trans
      ((mul_le_mul_of_nonneg_left htime' hC.le).trans ?_)
    linarith only [mul_nonneg hC.le hT]
  · intro x hx
    rw [← hrep ⟨x, subset_closure (exit_closed_middle_subset y n hx)⟩]
    have hxc : x ∈ cubeSetAt y n :=
      (exit_cubeSetAt_eq_openCube y n).symm ▸ exit_closed_middle_subset y n hx
    have hs : openCube y ((3 : ℝ) ^ (n - 1)) ⊆ cubeSetAt y n := fun z hz =>
      (exit_cubeSetAt_eq_openCube y n).symm ▸ exit_closed_middle_subset y n (subset_closure hz)
    have hl := ContinuousWithinAt.closure_le hx continuousWithinAt_const ((hv.2 x hxc).mono hs)
      (fun z hz => hlower (min_le_left _ _) z (by rwa [exit_cubeSetAt_eq_openCube]))
    refine le_trans ?_ hl
    have hh := mul_le_mul_of_nonneg_left htime (inv_nonneg.2 hC.le)
    rw [mul_inv]
    linarith only [hh]

end SpontaneousStochasticity.Goodexit
