module

public import SpontaneousStochasticity.Sharp.Green.Curves
public import SpontaneousStochasticity.Sharp.Green.Operator
public import SpontaneousStochasticity.Viscous.Exist.Representative
import SpontaneousStochasticity.Sharp.Green.Stopped
import SpontaneousStochasticity.Sharp.Green.Occupation
import SpontaneousStochasticity.Invariance.KilledPairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differentiating a killed expectation with a moving potential. -/

open Homogenization MeasureTheory MarkovProcess Set Filter Topology
open scoped BoundedContinuousFunction

namespace SpontaneousStochasticity.Sharp.Green
open Viscous Invariance
public section
noncomputable section

variable {d : ℕ} {Q : Set (Vec d)} {L : Vec d → PathLaw d}
  {γ : ℝ} {hg : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ} {ν : Ioi (0 : ℝ)}
  {z x : Vec d} {l h : ℝ} {B : Space d →L[ℝ] Space d}

/-- Agreement of a bounded linear operator with zero-extended occupation. -/
@[expose] def Represents (Q : Set (Vec d)) (L : Vec d → PathLaw d)
    (B : Space d →L[ℝ] Space d) : Prop :=
  ∀ f x, B f x = Q.indicator (occ Q L f) x

theorem Represents.inside (hB : Represents Q L B) (f : Space d) (hx : x ∈ Q) :
    B f x = occ Q L f x := (hB f x).trans (indicator_of_mem hx _)

theorem Represents.outside (hB : Represents Q L B) (f : Space d) (hx : x ∉ Q) :
    B f x = 0 := (hB f x).trans (indicator_of_notMem hx _)

/-- The killed transition at one start, as a linear functional. -/
def trans (hQ : IsOpen Q) (L : Vec d → PathLaw d) (x : Vec d) (t : ℝ) :
    Space d →L[ℝ] ℝ := by
  let T : Space d →ₗ[ℝ] ℝ := {
    toFun := fun f => killed Q L t f x
    map_add' := fun f g => integral_add
      (integrable_dissipation_path_transition L ⟨Q,hQ⟩ t.toNNReal f x)
      (integrable_dissipation_path_transition L ⟨Q,hQ⟩ t.toNNReal g x)
    map_smul' := fun c f => integral_const_mul c _ }
  exact T.mkContinuous 1 fun f => by
    rw [one_mul]
    exact killed_bound (norm_nonneg f) (fun y _ => f.norm_coe_le_norm y) t x

theorem trans_eq (hQ : IsOpen Q) (L : Vec d → PathLaw d) (x : Vec d) (t : ℝ) (f : Space d) :
    trans hQ L x t f = killed Q L t f x := by rfl

theorem trans_dist (hQ : IsOpen Q) (L : Vec d → PathLaw d) (x : Vec d) (t : ℝ)
    (f g : Space d) : dist (trans hQ L x t f) (trans hQ L x t g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, trans_eq]
  exact killed_bound (norm_nonneg (f - g)) (fun y _ => (f - g).norm_coe_le_norm y) t x

private theorem varying_limit (hQ : IsOpen Q) {p : Filter ℝ}
    {f : Space d} {u : ℝ → Space d} {b : ℝ}
    (hu : Tendsto u p (𝓝 f))
    (hf : Tendsto (fun t => trans hQ L x (t*h) f) p (𝓝 b)) :
    Tendsto (fun t => trans hQ L x (t*h) (u t)) p (𝓝 b) := by
  apply hf.congr_dist
  exact squeeze_zero (fun _ => dist_nonneg) (fun t => trans_dist hQ L x (t*h) f (u t))
    (by simpa using (tendsto_const_nhds (x := f)).dist hu)

theorem varying_cont (hQ : IsOpen Q) {u : ℝ → Space d}
    (hu : ContinuousOn u I)
    (hf : ∀ s ∈ I, ContinuousOn (fun t => trans hQ L x (t*h) (u s)) I) :
    ContinuousOn (fun t => trans hQ L x (t*h) (u t)) I :=
  fun s hs => varying_limit hQ (hu s hs) (hf s hs s hs)

/-- In the difference quotient one can freeze the data at the base time.
The remaining slope converges uniformly before applying the contraction. -/
theorem varying_deriv (hQ : IsOpen Q) {u : ℝ → Space d} {s b : ℝ} {v : Space d}
    (hu : HasDerivAt u v s)
    (hf : HasDerivAt (fun t => trans hQ L x (t*h) (u s)) b s)
    (hv : ContinuousAt (fun t => trans hQ L x (t*h) v) s) :
    HasDerivAt (fun t => trans hQ L x (t*h) (u t)) (b + trans hQ L x (s*h) v) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hu hf ⊢
  have ht := varying_limit hQ hu (hv.tendsto.mono_left nhdsWithin_le_nhds)
  apply (hf.add ht).congr
  intro t
  simp only [slope_def_module, map_smul, map_sub, smul_eq_mul]
  ring

variable [NeZero d]

end
end
end SpontaneousStochasticity.Sharp.Green
