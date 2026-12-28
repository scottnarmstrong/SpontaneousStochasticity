module

public import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
public import SpontaneousStochasticity.CurrentResults.Interfaces.Variational
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Statements.Defs.IsBoundedEnergyTrialSequence
public import SpontaneousStochasticity.Statements.Defs.Yaglom.PosReal
import SpontaneousStochasticity.Deductions.Current.Pairings
import SpontaneousStochasticity.Deductions.StrongTrials.Compactness
import SpontaneousStochasticity.Deductions.StrongTrials.Fourier
import SpontaneousStochasticity.Domain.ZeroExtension
import SpontaneousStochasticity.Endpoint.DerivativeBesselMap

/-! # The uniform trial bound and strong convergence of the zero-extended gradients -/

public section

namespace SpontaneousStochasticity.Deductions.StrongTrials

open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open CurrentOperatorLimit CurrentResults Filter Homogenization Interfaces.Domain LineDeriv
open MeasureTheory TemperedDistribution TopologicalSpace Yaglom
open scoped ENNReal SchwartzMap Topology

variable {d : ℕ} {Q : Opens (Vec d)} {γ : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ
local notation "m" i => EuclideanSpace.single (𝕜 := ℝ) i 1

/-- Weak boundedness of both trial coordinates and the energy bound give a
common Sobolev bound for all sufficiently small viscosities in the sequence. -/
theorem trial_potential_bound {hg : 0 < γ ∧ γ ≤ 1 / 32} {k : OmegaReg d γ}
    {u w : ScalarL2 (Q : Set (Vec d))} {ν : ℕ → PosReal} {p : ℕ → DirichletTrial Q}
    (ht : IsBoundedEnergyTrialSequence hg k u w ν p) {t C : ℝ} (hC : 0 ≤ C)
    (hreg : ∀ a : PosReal, a.1 ≤ 1 → ∀ r : DirichletTrial Q,
      let e := currentEnergy hg k a r.1.toH1Function r.2
      e < ⊤ ∧ HasSobolevNormLE t (extendedPotential r)
        (C * Real.sqrt (‖potential r‖ ^ 2 + ‖r.2.1.2‖ ^ 2 + e.toReal))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop, HasSobolevNormLE t (extendedPotential (p n)) R := by
  have hw := Current.weak_trials ht
  obtain ⟨A, hA, hu⟩ :=
    Current.current_weak_norm_bounded (fun n => potential (p n)) u (fun f => (hw f).1)
  obtain ⟨D, hD, hv⟩ :=
    Current.current_weak_norm_bounded (fun n => (p n).2.1.2) w (fun f => (hw f).2)
  let e n := currentEnergy hg k (ν n) (p n).1.toH1Function (p n).2
  let R := C * Real.sqrt (A ^ 2 + D ^ 2 + (⨆ n, e n).toReal)
  refine ⟨R, by dsimp [R]; positivity, ?_⟩
  filter_upwards [ht.1.eventually (gt_mem_nhds zero_lt_one)] with n hn
  obtain ⟨a, b, ha, hb, hnorm⟩ := (hreg (ν n) hn.le (p n)).2
  exact ⟨a, b, ha, hb, hnorm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hu n) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hv n) 2))
      (ENNReal.toReal_mono ht.2.1.ne (le_iSup e n)))) hC)⟩

/-- Bessel representatives of the trial potentials converge strongly below
any order at which the potentials are uniformly bounded. -/
theorem trial_potential_convergence (hb : Bornology.IsBounded (Q : Set (Vec d)))
    {u w : ScalarL2 (Q : Set (Vec d))} {p : ℕ → DirichletTrial Q}
    (hw : WeakTrialLimit p u w) {s t C : ℝ} (hst : s < t) (hC : 0 ≤ C)
    (hreg : ∀ᶠ n in atTop, HasSobolevNormLE t (extendedPotential (p n)) C) :
    let hQ := Q.isOpen.measurableSet
    ∃ (V : ℕ → L²) (v : L²),
      (∀ᶠ n in atTop, B s (ι₂ (oplimitZeroExtendL2 hQ (potential (p n)))) = ι₂ (V n)) ∧
        B s (ι₂ (oplimitZeroExtendL2 hQ u)) = ι₂ v ∧ Tendsto V atTop (𝓝 v) := by
  intro hQ
  obtain ⟨K, _, hK⟩ :=
    Current.current_weak_norm_bounded (fun n => potential (p n)) u (fun f => (hw f).1)
  obtain ⟨A, _, hfourier⟩ :=
    fourier_weak_zero_extension hQ hb (fun n => potential (p n)) u (fun f => (hw f).1) K hK
  apply bessel_strong_of_fourier hst _ _ hC _ hfourier
  filter_upwards [hreg] with n hn
  obtain ⟨a, b, ha, hb, hnorm⟩ := hn
  have hz : (oplimitZeroExtendL2 hQ (potential (p n)) : E → ℂ) =ᵐ[volume]
      (fun x => Complex.ofReal (extendedPotential (p n) (WithLp.ofLp x))) :=
    oplimitZeroExtendL2_ae hQ (potential (p n))
  have he : a = oplimitZeroExtendL2 hQ (potential (p n)) := Lp.ext (Filter.EventuallyEq.trans ha hz.symm)
  exact ⟨b, he ▸ hb, hnorm⟩

/-- The derivative of the extended potential is represented by the
zero-extended gradient because each trial has zero trace. -/
theorem trial_gradient_extension (hb : Bornology.IsBounded (Q : Set (Vec d)))
    (p : DirichletTrial Q) (i : Fin d) :
    let hQ := Q.isOpen.measurableSet
    ∃ g : L²,
      (∀ᵐ x ∂(volume : Measure E), g x = Complex.ofReal
        ((Q : Set (Vec d)).indicator (fun y => p.1.toH1Function.grad y i) (WithLp.ofLp x))) ∧
      lineDerivOp (m i) (ι₂ (oplimitZeroExtendL2 hQ (potential p))) = ι₂ g := by
  intro hQ
  let g := (Q : Set (Vec d)).indicator (fun y => p.1.toH1Function.grad y i)
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hQ).2 (p.1.toH1Function.grad_memL2 i)
  have hgc : MemLp (fun x : E => Complex.ofReal (g (WithLp.ofLp x))) 2 volume :=
    (hg.comp_measurePreserving (PiLp.volume_preserving_ofLp _)).ofReal
  refine ⟨hgc.toLp _, hgc.coeFn_toLp, ?_⟩
  rw [← EuclideanSpace.basisFun_apply]
  exact Domain.domain_dirichlet_fourier_derivative hQ hb p.1 i _ hgc.coeFn_toLp

/-- Coordinate derivatives act continuously on Bessel representatives,
with a loss of one Sobolev order. -/
theorem trial_derivative_maps (s : ℝ) :
    ∃ T : Fin d → L² →L[ℂ] L², ∀ i (a : L²) (D : 𝓢'(E, ℂ)),
      B s D = ι₂ a → B (s - 1) (lineDerivOp (m i) D) = ι₂ (T i a) := by
  choose T hT using fun i : Fin d => Endpoint.exists_bessel_derivative_clm s (m i)
  exact ⟨T, hT⟩

/-- A convergent sequence of extended potential representatives controls both
the potential difference and its gradient in the corresponding vector norm. -/
theorem potential_gradient_difference {s : ℝ} {u : ScalarL2 (Q : Set (Vec d))}
    {p : ℕ → DirichletTrial Q} {V : ℕ → L²} {v : L²}
    (hV : ∀ᶠ n in atTop,
      B s (ι₂ (oplimitZeroExtendL2 Q.isOpen.measurableSet (potential (p n)))) = ι₂ (V n))
    (hv : B s (ι₂ (oplimitZeroExtendL2 Q.isOpen.measurableSet u)) = ι₂ v)
    (hlim : Tendsto V atTop (𝓝 v)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, let e := extendedPotential (p n) - (Q : Set (Vec d)).indicator (⇑u)
      HasSobolevNormLE s e ε ∧ hasDomainGradientSobolevNormLE (s - 1) e ε := by
  let hQ := Q.isOpen.measurableSet
  let Z := oplimitZeroExtendL2 hQ
  obtain ⟨T, hT⟩ := trial_derivative_maps (d := d) s
  have hzero : Tendsto (fun n => V n - v) atTop (𝓝 0) := by
    simpa only [sub_self] using hlim.sub (tendsto_const_nhds (x := v))
  have hs : Tendsto (fun n => Real.sqrt (∑ i, ‖T i (V n - v)‖ ^ 2)) atTop (𝓝 0) := by
    have hc (i : Fin d) : Tendsto (fun n => ‖T i (V n - v)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        using (((T i).continuous.tendsto 0).comp hzero).norm.pow 2
    have hsum : Tendsto (fun n => ∑ i, ‖T i (V n - v)‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hc i)
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsum
  have hn := hzero.norm.eventually (gt_mem_nhds (show ‖(0 : L²)‖ < ε by simpa using hε))
  filter_upwards [hV, hn, hs.eventually (gt_mem_nhds hε)] with n hVn hnorm hgrad
  let a := Z (potential (p n)) - Z u
  have ha : ∀ᵐ x ∂(volume : Measure E), a x =
      Complex.ofReal ((extendedPotential (p n) - (Q : Set (Vec d)).indicator (⇑u))
        (WithLp.ofLp x)) := by
    filter_upwards [Lp.coeFn_sub (Z (potential (p n))) (Z u),
      oplimitZeroExtendL2_ae hQ (potential (p n)), oplimitZeroExtendL2_ae hQ u] with x hx h1 h2
    rw [show a x = _ from hx, Pi.sub_apply, h1, h2, ← Complex.ofReal_sub]
    rfl
  have hb : B s (ι₂ a) = ι₂ (V n - v) := by
    dsimp only [a, Z]
    rw [map_sub, map_sub, hVn, hv, map_sub]
  exact ⟨⟨a, V n - v, ha, hb, hnorm.le⟩,
    ⟨a, (fun i => T i (V n - v)), ha, fun i => hT i _ _ hb, hgrad.le⟩⟩

end SpontaneousStochasticity.Deductions.StrongTrials
