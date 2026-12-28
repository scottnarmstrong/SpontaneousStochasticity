module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
import SpontaneousStochasticity.CurrentResults.Limits.Diagonal
import SpontaneousStochasticity.CurrentResults.Limits.Lower
import SpontaneousStochasticity.CurrentResults.Limits.Operators

/-! # The lower bound and recovery for Dirichlet trials at fixed load -/

public section

namespace SpontaneousStochasticity.CurrentResults.Limits

open Filter Homogenization Yaglom
open scoped ENNReal Topology

variable {d : ℕ} [NeZero d] {γ : ℝ} {hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32}
  {k : OmegaReg d γ} {M : ℕ+} {lam : PosReal}
  {R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d))}
  {ν : ℕ → PosReal}

/-- Proposition 10.5, Step 1. The weak convergence of both trial coordinates
gives the lower bound without any energy bound on the sequence. -/
theorem trial_lower (hres : loadsResidualsStmt) (hd : 2 ≤ d)
    (hlim : DissipationLimit hg k M lam R) (hν : Tendsto ν atTop rightZero)
    {u w : ScalarL2 (triadicCube d M : Set (Vec d))}
    (t : ℕ → DirichletTrial (triadicCube d M)) (ht : WeakTrialLimit t u w) :
    ENNReal.ofReal (lam.1⁻¹ * ‖lam.1 • u + w‖ ^ 2) + residualSup lam R u w ≤
      liminf (fun n => trialCost hg k lam (ν n) (t n)) atTop := by
  let H := ScalarL2 (triadicCube d M : Set (Vec d))
  let p : H := lam.1 • u + w
  let pn (n : ℕ) := load lam (t n)
  let A (n : ℕ) : H →L[ℝ] H := Smoothrate.smoothrateViscousOperator hg k 0
    ((3 : ℝ) ^ M.val) (ν n) lam
  have hp (h : H) : Tendsto (fun n => inner ℝ h (pn n)) atTop (𝓝 (inner ℝ h p)) := by
    have hv := ((ht h).1.const_mul lam.1).add (ht h).2
    rw [← real_inner_smul_right, ← inner_add_right] at hv
    refine hv.congr fun n => ?_
    rw [← real_inner_smul_right, ← inner_add_right]
    rfl
  choose T hT using fun n => hres d hd γ hg k M lam (ν n)
  choose b hb using fun n => ((hT n).2.1 (t n)).exists
  have htrial (n : ℕ) := (hT n).2.2.1 (t n) (b n) (hb n)
  have hA : Tendsto A atTop (𝓝 R) := hlim.1.comp hν
  have hq (h : H) : Tendsto (fun n => inner ℝ (T n (b n)) h) atTop
      (𝓝 (inner ℝ (u - R p) h)) := by
    have hu : Tendsto (fun n => inner ℝ (potential (t n)) h) atTop (𝓝 (inner ℝ u h)) := by
      rw [real_inner_comm h u]
      exact (ht h).1.congr fun n => real_inner_comm _ _
    rw [inner_sub_left]
    refine (hu.sub (weak_resolvent hp hA h)).congr fun n => ?_
    change inner ℝ (potential (t n)) h - inner ℝ (A n (pn n)) h = _
    rw [(htrial n).1, inner_add_left]
    exact add_sub_cancel_left _ _
  have hD : Tendsto (fun n => dissipationOperator lam (A n)) atTop
      (𝓝 (dissipationOperator lam R)) := hlim.2.1.comp hν
  simp_rw [fun n => (htrial n).2]
  exact lower_bound (inv_nonneg.mpr lam.2.le) hp hq (fun n => (hT n).2.2.2.2.2.1) hD

/-- Proposition 10.5, Step 2. Choose a residual in the range of each
viscous adjoint and realize the same prescribed load at every index. -/
theorem trial_recovery (hres : loadsResidualsStmt) (hd : 2 ≤ d)
    (hlim : DissipationLimit hg k M lam R) (hν : Tendsto ν atTop rightZero)
    {u w : ScalarL2 (triadicCube d M : Set (Vec d))} (hfin : residualSup lam R u w < ⊤) :
    ∃ (t : ℕ → DirichletTrial (triadicCube d M))
      (b : ℕ → HilbertVectorL2 (triadicCube d M : Set (Vec d))),
      (∀ n, load lam (t n) = lam.1 • u + w ∧ HasResidual hg k (ν n) (t n) (b n)) ∧
      Tendsto (fun n => potential (t n)) atTop (𝓝 u) ∧
      Tendsto (fun n => (t n).2.1.2) atTop (𝓝 w) ∧
      Tendsto (fun n => ENNReal.ofReal (‖b n‖ ^ 2)) atTop (𝓝 (residualSup lam R u w)) := by
  let H := ScalarL2 (triadicCube d M : Set (Vec d))
  let p : H := lam.1 • u + w
  let A (n : ℕ) : H →L[ℝ] H := Smoothrate.smoothrateViscousOperator hg k 0
    ((3 : ℝ) ^ M.val) (ν n) lam
  let D (n : ℕ) := dissipationOperator lam (A n)
  have hA : Tendsto A atTop (𝓝 R) := hlim.1.comp hν
  have hD : Tendsto D atTop (𝓝 (dissipationOperator lam R)) := hlim.2.1.comp hν
  obtain ⟨h, him, hval⟩ := diagonal_directions (q := u - R p)
    (mul_pos (by norm_num : (0 : ℝ) < 4) lam.2) (dissipation_symmetric lam R) hlim.2.2 hD rfl hfin
  choose T hT using fun n => hres d hd γ hg k M lam (ν n)
  let b (n : ℕ) := (T n).adjoint (h n)
  choose t ht using fun n => (hT n).2.2.2.1 p (b n)
  have hprod (n : ℕ) : (T n).comp (T n).adjoint = D n := (hT n).2.2.2.2.2.1
  have hu : Tendsto (fun n => potential (t n)) atTop (𝓝 u) := by
    have htend := (tendsto_apply hA p).add him
    rw [add_sub_cancel] at htend
    refine htend.congr fun n => ?_
    rw [(ht n).2.2, ← hprod]
    rfl
  refine ⟨t, b, fun n => ⟨(ht n).1, (ht n).2.1⟩, hu, ?_, ?_⟩
  · have hw := (tendsto_const_nhds (x := p)).sub (hu.const_smul lam.1)
    have he : p - lam.1 • u = w := add_sub_cancel_left _ _
    rw [he] at hw
    refine hw.congr fun n => ?_
    rw [← (ht n).1, load, add_sub_cancel_left]
  · exact hval.congr fun n => congrArg ENNReal.ofReal (adjoint_square (hprod n) (h n)).symm

end SpontaneousStochasticity.CurrentResults.Limits
