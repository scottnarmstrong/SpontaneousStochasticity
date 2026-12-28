module

public import SpontaneousStochasticity.UniformRates.Completion.Distance
public import SpontaneousStochasticity.Pairing.ClosedMapL2
import SpontaneousStochasticity.Smoothrate.ViscousAdjoint
import SpontaneousStochasticity.Strongrate.SampleBounds
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Continuous linear realizations at positive viscosity -/

public section

namespace SpontaneousStochasticity.UniformRates.Completion

open Homogenization MeasureTheory Resolvent Set Pairing Smoothrate
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ}

section
variable {Q : Set (Vec d)} [CompactSpace (closure Q)] [IsFiniteMeasure (volume.restrict Q)]

/-- On an open set the L² class determines a continuous function on its closure. -/
private theorem restriction_injective (hQ : IsOpen Q) :
    Function.Injective (pairingClosedMapToL2 (E := ℝ) hQ.measurableSet) := by
  intro v w h
  have he : pairingClosedMapExtension v =ᵐ[volume.restrict Q] pairingClosedMapExtension w := by
    refine (coeFn_pairingClosedMapToL2 hQ.measurableSet v).symm.trans ?_
    rw [h]
    exact coeFn_pairingClosedMapToL2 hQ.measurableSet w
  have hv := continuousOn_pairingClosedMapExtension v
  have hw := continuousOn_pairingClosedMapExtension w
  have heQ := Measure.eqOn_open_of_ae_eq he hQ (hv.mono subset_closure) (hw.mono subset_closure)
  ext x
  have hx := heQ.of_subset_closure hv hw subset_closure Subset.rfl x.2
  simpa only [pairingClosedMapExtension, dite_eq_left x.2] using hx

omit [IsFiniteMeasure (volume.restrict Q)] in
private theorem norm_le_of_ae (hQ : IsOpen Q) (v : C(closure Q, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ x ∂volume.restrict Q, |pairingClosedMapExtension v x| ≤ M) :
    ‖v‖ ≤ M := by
  have hc := (continuousOn_pairingClosedMapExtension v).abs
  have he : (fun x => min |pairingClosedMapExtension v x| M) =ᵐ[volume.restrict Q]
      fun x => |pairingClosedMapExtension v x| := h.mono fun _ hx => min_eq_left hx
  have hm := hc.inf' (continuousOn_const (c := M))
  have heQ := Measure.eqOn_open_of_ae_eq he hQ (hm.mono subset_closure) (hc.mono subset_closure)
  apply (ContinuousMap.norm_le _ hM).mpr
  intro x
  have hx := min_eq_left_iff.mp (heQ.of_subset_closure hm hc subset_closure Subset.rfl x.2)
  simpa only [pairingClosedMapExtension, dite_eq_left x.2, Real.norm_eq_abs] using hx

private theorem factor_onLoad (A : Operators Q)
    (V : KilledBoundedLoad Q → C(closure Q, ℝ))
    (h : ∀ f, A.1 f = V ⟨inclusion Q f, inclusion_memLp f⟩) :
    onLoad A = V := by
  funext f
  rw [onLoad, h]
  exact congrArg V (Subtype.ext (inclusion_toLp f))

end

variable [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
    (j : OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (ν lam : Ioi (0 : ℝ))
    [CompactSpace (closure (openCube z r))] [IsFiniteMeasure (volume.restrict (openCube z r))]

private theorem restrict_rep (f : KilledBoundedLoad (openCube z r)) :
    pairingClosedMapToL2 (killed_openCube_domain z r).isOpen.measurableSet
      (killedResolventRep hd hg j z hr ν.2 lam.2.le f.1 f.2) =
      smoothrateViscousOperator hg j z r ν lam f.1 := by
  have hm := (killed_openCube_domain z r).isOpen.measurableSet
  have he := ((killedResolventRep_spec hd hg j z hr ν.2 lam.2.le f.1 f.2 _).2 rfl).2
  rw [smoothrateViscousOperator_apply]
  apply Lp.ext
  refine (coeFn_pairingClosedMapToL2 hm _).trans ?_
  filter_upwards [he, ae_restrict_mem hm] with x hx hxQ
  rw [pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
  exact (hx _).symm

/-- Linearity follows by restricting the representatives to L². The maximum
principle supplies the uniform bound on the closure. -/
private theorem exists_uniform_operator :
    ∃ R : Lp ℝ ∞ (volume.restrict (openCube z r)) →L[ℝ] C(closure (openCube z r), ℝ),
      ∀ f, R f = killedResolventRep hd hg j z hr ν.2 lam.2.le
        (inclusion (openCube z r) f) (inclusion_memLp f) := by
  let Q := openCube z r
  let m := volume.restrict Q
  have hQ : IsOpen Q := (killed_openCube_domain z r).isOpen
  let V (f : Lp ℝ ∞ m) := killedResolventRep hd hg j z hr ν.2 lam.2.le
    (inclusion Q f) (inclusion_memLp f)
  let T := smoothrateViscousOperator hg j z r ν lam
  have he (f : Lp ℝ ∞ m) : pairingClosedMapToL2 hQ.measurableSet (V f) = T (inclusion Q f) :=
    restrict_rep hd hg j z hr ν lam ⟨_, inclusion_memLp f⟩
  let L : Lp ℝ ∞ m →ₗ[ℝ] C(closure Q, ℝ) :=
    { toFun := V
      map_add' := by
        intro f g
        apply restriction_injective hQ
        rw [he, map_add, map_add, map_add, he, he]
      map_smul' := by
        intro a f
        apply restriction_injective hQ
        rw [he, map_smul, map_smul, map_smul, he]
        rfl }
  have hb (f : Lp ℝ ∞ m) : ‖L f‖ ≤ lam.val⁻¹ * ‖f‖ := by
    apply norm_le_of_ae hQ (V f) (mul_nonneg (inv_nonneg.mpr lam.2.le) (norm_nonneg _))
    have ht := he f
    unfold T at ht
    rw [smoothrateViscousOperator_apply] at ht
    have hu := Strongrate.strongrate_resolvent_abs_le hg j z r ν lam
      ⟨inclusion Q f, inclusion_memLp f⟩
    have ha := coeFn_pairingClosedMapToL2 hQ.measurableSet (V f)
    rw [ht] at ha
    filter_upwards [hu, ha] with x hx hx'
    rw [← hx']
    exact hx.trans_eq (by rw [inclusion_norm, ENNReal.toReal_ofReal (norm_nonneg _)])
  exact ⟨L.mkContinuous lam.val⁻¹ hb, fun _ => rfl⟩

/-- The two realizations of the resolvent at positive viscosity. -/
noncomputable def viscous : Operators (openCube z r) :=
  ⟨(exists_uniform_operator hd hg j z hr ν lam).choose, smoothrateViscousOperator hg j z r ν lam⟩

theorem onLoad_viscous :
    onLoad (viscous hd hg j z hr ν lam) = fun f =>
      killedResolventRep hd hg j z hr ν.2 lam.2.le f.1 f.2 :=
  factor_onLoad _ _ (exists_uniform_operator hd hg j z hr ν lam).choose_spec

theorem viscous_snd :
    ⇑(viscous hd hg j z hr ν lam).2 =
      fun f => toL2 (killedResolvent hg j z r ν.2 lam.2.le f) :=
  funext (smoothrateViscousOperator_apply hg j z r ν lam)

theorem viscous_boundary (f : Lp ℝ ∞ (volume.restrict (openCube z r)))
    (x : closure (openCube z r)) (hx : x.1 ∉ openCube z r) :
    (viscous hd hg j z hr ν lam).1 f x = 0 := by
  have he : (viscous hd hg j z hr ν lam).1 f = _ :=
    (exists_uniform_operator hd hg j z hr ν lam).choose_spec f
  rw [he]
  exact ((killedResolventRep_spec hd hg j z hr ν.2 lam.2.le _ (inclusion_memLp f) _).2 rfl).1 x hx

/-- On bounded data the continuous realization restricts to the scalar resolvent. -/
theorem viscous_compatible (f : KilledBoundedLoad (openCube z r)) :
    pairingClosedMapToL2 (killed_openCube_domain z r).isOpen.measurableSet
      (onLoad (viscous hd hg j z hr ν lam) f) = (viscous hd hg j z hr ν lam).2 f.1 := by
  rw [onLoad_viscous]
  exact restrict_rep hd hg j z hr ν lam f

/-- Reversing the stream gives the adjoint on scalar L². -/
theorem viscous_adjoint (f g : ScalarL2 (openCube z r)) :
    inner ℝ ((viscous hd hg j z hr ν lam).2 f) g =
      inner ℝ f ((viscous hd hg (killedNegateSample j) z hr ν lam).2 g) := by
  have he := (smoothrateViscousOperator hg j z r ν lam).adjoint_inner_right f g
  rw [adjoint_smoothrateViscousOperator] at he
  exact he.symm

end SpontaneousStochasticity.UniformRates.Completion
