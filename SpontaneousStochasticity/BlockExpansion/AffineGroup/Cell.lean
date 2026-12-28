module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Carrier
import all SpontaneousStochasticity.Trace.ZeroBoundary
import all SpontaneousStochasticity.LocalBlock.DirichletSplit
import SpontaneousStochasticity.Fixed.PhysicalCarrier
import SpontaneousStochasticity.Energy.AverageMoment
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddClassCornerMoments
import Mathlib.Analysis.Convex.Measure

/-! # Local estimates for the difference from an affine Dirichlet solution -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open Algsuperdiff.Section4.Provider.ExcessDecay FractionalNecas

theorem spatial_eq {E : Type*} [NormedAddCommGroup E] (z : Vec d) (j : ℤ)
    {g : Vec d → E} (hg : MemLp g 2 (volume.restrict (cube z j))) :
    spatialL2 (cube z j) g =
      ENNReal.ofReal (normalizedL2On (cube z j) (fun x => ‖g x‖)) := by
  have hp : (0 : ℝ) < 3 ^ j := by positivity
  have hμ : necasCubeMeasure z ((3 : ℝ) ^ j) =
      (volume (cube z j))⁻¹ • volume.restrict (cube z j) := by
    unfold cube
    rw [necas_cube_measure_eq_restrict z hp, Classical.volume_openCube_side z hp,
      ENNReal.ofReal_inv_of_pos (by positivity)]
  unfold spatialL2
  rw [← hμ]
  refine (Energy.block_normalizedL2On_eq_eLpNorm z hp ?_).symm
  rw [hμ]
  apply hg.smul_measure
  rw [ENNReal.inv_ne_top, cube, Classical.volume_openCube_side z hp]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem spatial_real (z : Vec d) (j : ℤ) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (cube z j))) :
    spatialL2 (cube z j) g = ENNReal.ofReal (normalizedL2On (cube z j) g) := by
  rw [spatial_eq z j hg]
  simp only [normalizedL2On, Real.norm_eq_abs, sq_abs]

private theorem replace_trace {U : Set (Vec d)} {a : CoeffField d} {u : H1Function U}
    {p : Vec d} (hu : isDirichletCellPotential U a p u) {r : Vec d → ℝ}
    (he : u.toFun =ᵐ[volume.restrict U] r) :
    ∃ v : H1Function U, isDirichletCellPotential U a p v ∧ v.toFun = r ∧ v.grad = u.grad := by
  obtain ⟨⟨l, hl, hg, w, hw, hwg⟩, hweak⟩ := hu
  have hw' : w.toH1Function.toFun =ᵐ[volume.restrict U] r - l.toFun := by
    filter_upwards [he] with x hx
    rw [Pi.sub_apply, ← hx, hw]
    ring
  let w' : H10Function U :=
    { w with
      toH1Function := Trace.trace_h1_replace_value w.toH1Function hw'
      tendsto_approx := by
        refine w.tendsto_approx.congr (fun n => eLpNorm_congr_ae ?_)
        filter_upwards [hw'] with x hx
        exact congrArg (fun y => w.approx n x - y) hx }
  refine ⟨Trace.trace_h1_replace_value u he, ⟨⟨l, hl, hg, w', ?_, hwg⟩, hweak⟩, rfl, rfl⟩
  intro x
  change r x = l.toFun x + (r x - l.toFun x)
  ring

/-- Patch the representative on the closed inner cube. This keeps the original
gradient and the pointwise zero-trace decomposition on the larger cube. -/
theorem patch {U : Set (Vec d)} {a : CoeffField d} {u : H1Function U}
    {p : Vec d} (hu : isDirichletCellPotential U a p u)
    (z : Vec d) (j : ℤ) (f v : Vec d → ℝ)
    (he : v =ᵐ[volume.restrict (cube z j)] f - u.toFun) :
    ∃ w : H1Function U, isDirichletCellPotential U a p w ∧ w.grad = u.grad ∧
      Set.EqOn (f - w.toFun) v (closure (cube z j)) := by
  classical
  let W := cube z j
  have hconv : Convex ℝ W := by
    rw [show W = _ from Classical.openCube_eq_supBall z (by positivity : 0 < (3 : ℝ) ^ j)]
    exact convex_ball _ _
  let r := (closure W).piecewise (f - v) u.toFun
  have hae : u.toFun =ᵐ[volume.restrict U] r := by
    apply ae_restrict_of_ae
    have hm := (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)).isOpen.measurableSet
    have hfr : ∀ᵐ x ∂volume, x ∉ frontier W := by
      rw [ae_iff]
      simpa using hconv.addHaar_frontier volume
    filter_upwards [(ae_restrict_iff' hm).mp he, hfr] with x hx hx'
    by_cases h : x ∈ closure W
    · have h' : x ∈ W := interior_subset (by by_contra hn; exact hx' ⟨h, hn⟩)
      simp only [r, Set.piecewise_eq_of_mem _ _ _ h, Pi.sub_apply, hx h']
      change u.toFun x = f x - (f x - u.toFun x)
      ring
    · exact (Set.piecewise_eq_of_notMem _ (f - v) u.toFun h).symm
  obtain ⟨w, hw, hr, hg⟩ := replace_trace hu hae
  refine ⟨w, hw, hg, ?_⟩
  intro x hx
  rw [hr, Pi.sub_apply, show r x = _ from Set.piecewise_eq_of_mem _ (f - v) u.toFun hx, Pi.sub_apply]
  ring

private theorem oscillation_sub (z : Vec d) (j : ℤ) (f u l : H1Function (cube z j)) (c : ℝ) :
    let U := cube z j
    let w := (f-u).toFun
    spatialL2 U (fun x => w x - volumeAverage U w) ≤
      ENNReal.ofReal (normalizedL2On U (fun x => f.toFun x - l.toFun x - c) +
        normalizedL2On U (fun x => u.toFun x - l.toFun x)) := by
  intro U w
  have hv : volume U = ENNReal.ofReal (((3 : ℝ) ^ j) ^ d) :=
    Classical.volume_openCube_side z (by positivity)
  have hp : 0 < volume U := hv.symm ▸ ENNReal.ofReal_pos.mpr (by positivity)
  let : IsFiniteMeasure (volume.restrict U) :=
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)).isFiniteMeasure_restrict_volume
  have hw : MemLp w 2 (volume.restrict U) := (f-u).memL2
  rw [spatial_real z j (g := fun x => w x - volumeAverage U w) (hw.sub (memLp_const _))]
  apply ENNReal.ofReal_le_ofReal
  refine (normalizedL2On_sub_average_le_sub_const hp (hv.trans_ne ENNReal.ofReal_ne_top)
    (hw.integrable one_le_two) hw.integrable_sq c).trans ?_
  have h₁ : MemLp (fun x => f.toFun x - l.toFun x - c) 2 (volume.restrict U) :=
    (f.memL2.sub l.memL2).sub (memLp_const c)
  have h₂ : MemLp (fun x => u.toFun x - l.toFun x) 2 (volume.restrict U) :=
    u.memL2.sub l.memL2
  refine Eq.trans_le ?_ (Schauder.normalizedL2On_sub_le h₁ h₂)
  congr 1
  funext x
  simp only [w, H1Function.sub_toFun]
  ring

theorem size_congr {W : Set (Vec d)} {f v : Vec d → ℝ} (he : Set.EqOn f v W)
    (m : ℤ) (β ν s : ℝ) (g F : Vec d → Vec d) :
    localSize m β ν s W f g F = localSize m β ν s W v g F := by
  have hh : pairingHolderSeminormOn W (1-β) f = pairingHolderSeminormOn W (1-β) v := by
    unfold pairingHolderSeminormOn
    apply iSup_congr
    intro x
    apply iSup_congr
    intro hx
    apply iSup_congr
    intro y
    apply iSup_congr
    intro hy
    simp_rw [he hx, he hy]
  unfold localSize holderPairNorm
  rw [hh]

theorem cell_bound {m : ℤ} {z : Vec d} {a : CoeffField d} {ν β s C M D L : ℝ}
    {ζ : Vec d → ℝ} (ha : IsEllipticFieldOn ν L (cube z (m+2)) a)
    (hlocal : LocalBounds ζ m β ν s C M D z a) (hM : 1 ≤ M)
    {f u : H1Function (cube z (m+2))} {F : Vec d → Vec d} {p : Vec d}
    (hf : Loaded a β f F) (hc : ContinuousOn f.toFun (closure (cube z (m+1))))
    (hu : isDirichletCellPotential _ a p u) {A B T : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (happrox : ∃ c : ℝ, (3 : ℝ)^(-m) * normalizedL2On (cube z (m+2))
      (fun x => f.toFun x - vecDot p x - c) ≤ A)
    (hcor : ((3 : ℝ)^(m+2))⁻¹ * normalizedL2On (cube z (m+2))
      (fun x => u.toFun x - vecDot p x) ≤ B)
    (hload : loadSize m β s (cube z (m+2)) F ≤ ENNReal.ofReal T) :
    let U := cube z (m+2)
    let W := cube z (m+1)
    ∃ w : H1Function U, isDirichletCellPotential U a p w ∧
      ContinuousOn w.toFun (closure W) ∧
      Solves a U (f.toFun - w.toFun) (f.grad - w.grad) F ∧
      localSize m β ν s W (f.toFun - w.toFun) (f.grad - w.grad) F ≤
        ENNReal.ofReal (M * (A + 9 * B + T)) := by
  intro U W
  have hdiff : Loaded a β (f-u) F := by
    refine ⟨hf.1, ?_⟩
    intro t
    let J := LocalBlock.localBlock_weakTestLinear ha t
    have hzero : J u = 0 := by
      have hh := hu.2 t
      simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at hh
      exact hh
    change J (f-u) = _
    rw [map_sub, hzero, sub_zero]
    exact hf.2 t
  obtain ⟨v, hv, he, hsize⟩ := hlocal.1 (f-u) F hdiff
  have subval (q : H1Function U) : (f-q).toFun = f.toFun - q.toFun :=
    H1Function.sub_toFun _ _
  have subgrad (q : H1Function U) : (f-q).grad = f.grad - q.grad :=
    H1Function.sub_grad _ _
  rw [subval] at he
  rw [subgrad] at hsize
  obtain ⟨w, hw, hg, heq⟩ := patch hu z (m+1) f.toFun v he
  refine ⟨w, hw, (hc.sub hv).congr ?_, ?_, ?_⟩
  · intro x hx
    have hh := heq hx
    simp only [Pi.sub_apply] at hh ⊢
    linarith only [hh]
  · refine ⟨f-w, ?_, ?_, ?_⟩
    · rw [subval]
    · rw [subgrad]
    · intro t
      simpa only [H1Function.sub_grad, hg] using hdiff.2 t
  · rw [size_congr (heq.mono subset_closure), hg]
    refine hsize.trans ?_
    rw [ENNReal.ofReal_mul (zero_le_one.trans hM), ENNReal.ofReal_add (by positivity) hT]
    refine mul_le_mul_right (add_le_add ?_ hload) _
    obtain ⟨c, hc'⟩ := happrox
    obtain ⟨⟨l, hl, _, _⟩, _⟩ := hu
    refine (mul_le_mul_right (oscillation_sub z (m+2) f u l c) _).trans ?_
    simp only [hl]
    rw [← ENNReal.ofReal_mul (by positivity), mul_add]
    apply ENNReal.ofReal_le_ofReal
    refine add_le_add hc' ?_
    have he' : (3 : ℝ)^(-m) = 9 * ((3 : ℝ)^(m+2))⁻¹ := by
      rw [zpow_neg, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
      ring
    rw [he', mul_assoc]
    exact mul_le_mul_of_nonneg_left hcor (by norm_num)

end SpontaneousStochasticity.BlockExpansion.AffineGroup
