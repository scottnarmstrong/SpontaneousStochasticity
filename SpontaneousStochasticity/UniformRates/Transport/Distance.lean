module

public import SpontaneousStochasticity.UniformRates.Transport.Bounds
import SpontaneousStochasticity.Closed.BoundedIterate

/-! # Operator distance and the continuous Dirichlet representatives -/

public section

namespace SpontaneousStochasticity.UniformRates.Transport

open Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ}

private theorem abs_le_on_closure {Q : Set (Vec d)} (hQ : IsOpen Q)
    (v : C(closure Q, ℝ)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x : closure Q, x.1 ∉ Q → v x = 0)
    (ha : ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q, |v ⟨x, hx⟩| ≤ K)
    (x : closure Q) : |v x| ≤ K := by
  let w : C(closure Q, ℝ) := ⟨fun y => |v y|, v.continuous.abs⟩
  let u : C(closure Q, ℝ) := ⟨fun y => min |v y| K, v.continuous.abs.min continuous_const⟩
  have he : u = w := by
    apply killed_rep_ext hQ
    · intro y hy
      change min |v y| K = |v y|
      rw [hb y hy, abs_zero, min_eq_left hK]
    · filter_upwards [ha] with y hy h
      exact min_eq_left (hy h)
  exact min_eq_left_iff.mp (congrArg (fun f : C(closure Q, ℝ) => f x) he)

variable [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32)
  (j : OmegaReg d γ) (z : Vec d) {r : ℝ} (hr : 0 < r)
  (μ ν lam : Ioi (0 : ℝ)) {K : ℝ}

local notation "Q" => openCube z r
local notation "V" => (fun (t : Ioi (0 : ℝ)) (f : KilledBoundedLoad Q) =>
  killedResolventRep hd hg j z hr (Subtype.property t) (le_of_lt (Subtype.property lam)) (Subtype.val f) (Subtype.property f))
local notation "S" => (fun (t : Ioi (0 : ℝ)) (f : ScalarL2 Q) =>
  toL2 (killedResolvent hg j z r (Subtype.property t) (le_of_lt (Subtype.property lam)) f))

private theorem diff_rep (f : KilledBoundedLoad Q) :
    (∀ x : closure Q, x.1 ∉ Q → (V μ f - V ν f) x = 0) ∧
    ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q,
      (R hg j z r μ lam - R hg j z r ν lam) f.1 x = (V μ f - V ν f) ⟨x, hx⟩ := by
  have hm := (killedResolventRep_spec hd hg j z hr μ.2 lam.2.le f.1 f.2 _).2 rfl
  have hn := (killedResolventRep_spec hd hg j z hr ν.2 lam.2.le f.1 f.2 _).2 rfl
  constructor
  · intro x hx
    rw [ContinuousMap.sub_apply, hm.1 x hx, hn.1 x hx, sub_self]
  · rw [sub_apply, R_apply, R_apply]
    filter_upwards [Lp.coeFn_sub (S μ f.1) (S ν f.1), hm.2, hn.2] with x he hμ hν hx
    exact he.trans (congrArg₂ (· - ·) (hμ hx) (hν hx))

/-- Each of the two norms is bounded by the sum of the suprema. -/
theorem bounds_of_distance (hK : 0 < K)
    (h : operatorDistance (V μ) (V ν) (S μ) (S ν) ≤ ENNReal.ofReal K) :
    Bounds (R hg j z r μ lam - R hg j z r ν lam) K := by
  unfold operatorDistance at h
  apply Bounds.of_unit hK
  · intro f hf
    rw [sub_apply, R_apply, R_apply]
    apply (ENNReal.ofReal_le_ofReal_iff hK.le).mp
    refine le_trans ?_ ((le_add_self (α := ℝ≥0∞) ..).trans h)
    exact le_iSup_of_le f (le_iSup_of_le hf le_rfl)
  · intro f
    filter_upwards [(diff_rep hd hg j z hr μ ν lam f.1).2,
      ae_restrict_mem (μ := volume) (killed_openCube_domain z r).isOpen.measurableSet]
      with x he hx
    let y : closure Q := ⟨x, subset_closure hx⟩
    rw [he y.2, ContinuousMap.sub_apply]
    apply (ENNReal.ofReal_le_ofReal_iff hK.le).mp
    refine le_trans ?_ ((le_self_add (α := ℝ≥0∞) ..).trans h)
    exact le_iSup_of_le f (le_iSup_of_le y le_rfl)

/-- A bound for both norms on scalar classes gives the sum estimate,
including all points of the closed cube. -/
theorem distance_of_bounds (h : Bounds (R hg j z r μ lam - R hg j z r ν lam) K) :
    operatorDistance (V μ) (V ν) (S μ) (S ν) ≤ ENNReal.ofReal (K + K) := by
  rw [ENNReal.ofReal_add h.pos.le h.pos.le]
  apply add_le_add
  · refine iSup_le fun f => iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    have hf : ∀ᵐ y ∂volume.restrict Q, |f.1.1 y| ≤ 1 := by
      have hb := ENNReal.toReal_mono ENNReal.one_ne_top f.2
      rw [ENNReal.toReal_one] at hb
      exact (Closed.closed_load_ae_abs_le f.1).mono fun _ hy => hy.trans hb
    obtain ⟨hb, ha⟩ := diff_rep hd hg j z hr μ ν lam f.1
    refine abs_le_on_closure (killed_openCube_domain z r).isOpen _ h.pos.le hb ?_ x
    filter_upwards [ha, h.top _ _ one_pos hf] with y he hy hmem
    rwa [← he hmem, ← mul_one K]
  · refine iSup_le fun f => iSup_le fun hf => ENNReal.ofReal_le_ofReal ?_
    have h' := (h.l2 f).trans (mul_le_of_le_one_right h.pos.le hf)
    rwa [sub_apply, R_apply, R_apply] at h'

end SpontaneousStochasticity.UniformRates.Transport
