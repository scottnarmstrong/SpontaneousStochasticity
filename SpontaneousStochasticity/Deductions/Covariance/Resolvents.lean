module

public import SpontaneousStochasticity.PathResults.Interfaces.Laws
public import SpontaneousStochasticity.Scale.AffineCube
import SpontaneousStochasticity.LimitSelection.CubeData
import SpontaneousStochasticity.Viscous.Tests.Cube
import Mathlib.Topology.TietzeExtension
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-! # The continuous resolvent and its occupation on arbitrary cubes -/

public section

namespace SpontaneousStochasticity.Deductions.Covariance

open Homogenization MarkovProcess MeasureTheory Resolvent Scale Set Viscous
open DivergenceFormProcess.Form ZeroTraceSobolev PathResults LimitSelection
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℕ}

/-- The bounded scalar load of an ambient continuous function on an open cube. -/
def cubeLoad (c : Vec d) (r : ℝ) (F : C(Vec d, ℝ)) : KilledBoundedLoad (openCube c r) :=
  selectionCubeLoad c r (restrictCubeContinuous c r F)

theorem cubeLoad_ae (c : Vec d) (r : ℝ) (F : C(Vec d, ℝ)) :
    (cubeLoad c r F).1 =ᵐ[volume.restrict (openCube c r)] ⇑F := by
  filter_upwards [selectionCubeLoad_ae c r (restrictCubeContinuous c r F),
    ae_restrict_mem (μ := volume) (killed_openCube_domain c r).isOpen.measurableSet] with x hx hQ
  rw [cubeLoad, hx, extendCubeDatum_apply, dite_eq_left hQ]
  rfl

/-- Pullback of a bounded load agrees with precomposition of its ambient function. -/
theorem cubeLoad_pullback (z c : Vec d) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (F : C(Vec d, ℝ)) (G : C(Vec d, ℝ)) (h : ∀ x, G (z + s • x) = F x) :
    affineCubePullbackLoad z c r hs (cubeLoad c r G) =
      cubeLoad (s⁻¹ • (c - z)) (r / s) F := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [affineCubePullbackLoad_ae z c r hs (cubeLoad c r G),
    (quasiMeasurePreserving_affine_openCube z c r hs).ae (cubeLoad_ae c r G),
    cubeLoad_ae (s⁻¹ • (c - z)) (r / s) F] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans ((h x).trans h₃.symm))

variable [NeZero d]

/-- The all-cube characterization gives a single discounted killed occupation
as the pointwise continuous representative of the Dirichlet resolvent. -/
theorem cube_resolvent_occupation (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    {L : Family d} (hL : IsViscousPathFamily hg j ν L)
    (c : Vec d) {r : ℝ} (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (F : C(Vec d, ℝ)) :
    let load := cubeLoad c r F
    ∀ x (hx : x ∈ openCube c r),
      killedResolventRep hd hg j c hr ν.2 ha load.1 load.2 ⟨x, subset_closure hx⟩ =
        ∫ w, occupationIntegral (openCube c r) a F w ∂(L x).toMeasure := by
  classical
  intro load x hx
  let Q := openCube c r
  let f := restrictCubeContinuous c r F
  obtain ⟨u, v, hv, hae, hweak, hocc⟩ := (hL.2 c r hr).2 a ha f
  have hw : IsScalarForcedWeakSolution (fun y => (ν.1 • (1 : Mat d)) + anchoredStream hg j y)
      Q (fun y => load.1 y - a * u.toH1Function.toFun y) u.toH1Function := by
    apply IsScalarForcedWeakSolution.congr_datum hweak
    filter_upwards [cubeLoad_ae c r F,
      ae_restrict_mem (μ := volume) (killed_openCube_domain c r).isOpen.measurableSet] with y hy hyQ
    simp only [dite_eq_left hyQ]
    change load.1 y - _ = F y - _
    rw [hy]
  have hclass := killedResolvent_eq_of_weak_lift hg j c r ν.2 ha load.1 u hw
  have hvrep : v = killedResolventRep hd hg j c hr ν.2 ha load.1 load.2 := by
    apply (killedResolventRep_spec hd hg j c hr ν.2 ha load.1 load.2 v).1
    refine ⟨hv, ?_⟩
    rw [← hclass, toL2_ofH10Function]
    filter_upwards [hae, u.toH1Function.coeFn_toScalarL2] with y hy hy' hyQ
    exact hy'.trans (hy hyQ)
  rw [← hvrep, hocc x hx]
  apply integral_congr_ae
  filter_upwards [] with w
  unfold occupationIntegral
  apply setIntegral_congr_fun (by
    exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
  intro t ht
  have hwQ : w t.toNNReal ∈ openCube c r :=
    ContinuousPath.mem_of_lt_exitTime Q w t.toNNReal ht.2
  change Real.exp (-a * t) * (if ht : w t.toNNReal ∈ openCube c r then f ⟨_, ht⟩ else 0) = _
  rw [dite_eq_left hwQ]
  rfl

/-- The representative is a continuous zero extension solving the weak
Dirichlet equation with the given ambient data. -/
theorem cube_resolvent_represents (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ) (ν : Ioi (0 : ℝ))
    (c : Vec d) {r : ℝ} (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) (F : C(Vec d, ℝ)) :
    let load := cubeLoad c r F
    let v := killedResolventRep hd hg j c hr ν.2 ha load.1 load.2
    ∃ V : Vec d → ℝ, represents (openCube c r) ν a (anchoredStream hg j) F V ∧
      ∀ x (hx : x ∈ openCube c r), V x = v ⟨x, subset_closure hx⟩ := by
  classical
  intro load v
  let Q := openCube c r
  have hQ : IsOpen Q := (killed_openCube_domain c r).isOpen
  obtain ⟨hv, hae⟩ := (killedResolventRep_spec hd hg j c hr ν.2 ha load.1 load.2 v).2 rfl
  obtain ⟨u, hclass, hw⟩ := killedResolvent_exists_weak_lift hg j c r ν.2 ha load.1
  obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq (s := closure Q) isClosed_closure v
  have heval (x : Vec d) (hx : x ∈ closure Q) : e x = v ⟨x, hx⟩ :=
    DFunLike.congr_fun he ⟨x, hx⟩
  let V := Q.indicator e
  have hV : Continuous V := by
    refine continuous_indicator ?_ e.continuous.continuousOn
    intro x hx
    exact (heval x hx.1).trans (hv ⟨x, hx.1⟩ (by
      change x ∉ Q
      rw [frontier, hQ.interior_eq] at hx
      exact hx.2))
  have hVeq (x : Vec d) (hx : x ∈ Q) : V x = v ⟨x, subset_closure hx⟩ :=
    (indicator_of_mem hx (⇑e)).trans (heval x (subset_closure hx))
  refine ⟨V, ⟨hV, fun x hx => indicator_of_notMem hx _, u, ?_, ?_⟩, hVeq⟩
  · rw [← hclass, toL2_ofH10Function] at hae
    filter_upwards [hae, u.toH1Function.coeFn_toScalarL2,
      ae_restrict_mem (μ := volume) hQ.measurableSet] with x hx hx' hxQ
    exact hx'.symm.trans ((hx (subset_closure hxQ)).trans (hVeq x hxQ).symm)
  · apply IsScalarForcedWeakSolution.congr_datum hw
    filter_upwards [cubeLoad_ae c r F] with x hx
    rw [hx]

end
end SpontaneousStochasticity.Deductions.Covariance
