module

public import SpontaneousStochasticity.Resolvent.Killed.Representative
public import SpontaneousStochasticity.Resolvent.Killed.MeasurableRepresentative
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Iterated killed resolvents

A nonempty string of discounted resolvents and bounded multipliers is
evaluated from the innermost load outwards.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open DivergenceFormProcess.Form Homogenization MeasureTheory
open ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} {gamma : ℝ} {Q : Set (Vec d)}

/-- Bounded scalar loads, with the measurable structure inherited from scalar L². -/
abbrev KilledBoundedLoad (Q : Set (Vec d)) :=
  {f : ScalarL2 Q // MemLp f ∞ (volume.restrict Q)}

private theorem killed_measurable_boundedLoad {P : Type*} [MeasurableSpace P]
    {F : P → KilledBoundedLoad Q} (h : Measurable (fun p => (F p).1)) :
    Measurable F :=
  h.subtype_mk

/-- Pointwise multiplication by a bounded load acts continuously on scalar L². -/
noncomputable def killedLoadMultiplier (f : KilledBoundedLoad Q) : ScalarL2 Q →L[ℝ] ScalarL2 Q :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict Q) ∞ 2 2 (f.2.toLp f.1)

theorem killedLoadMultiplier_ae (f : KilledBoundedLoad Q) (g : ScalarL2 Q) :
    killedLoadMultiplier f g =ᵐ[volume.restrict Q] fun x => f.1 x * g x := by
  have h : killedLoadMultiplier f g =ᵐ[volume.restrict Q] (fun x => f.2.toLp f.1 x * g x) :=
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := (2 : ENNReal)) (f.2.toLp f.1) g
  filter_upwards [h, f.2.coeFn_toLp] with x hx hf
  exact hx.trans (congrArg (fun t : ℝ => t * g x) hf)

/-- The product load stays bounded. -/
@[expose] noncomputable def killedLoadProduct (f g : KilledBoundedLoad Q) : KilledBoundedLoad Q :=
  ⟨killedLoadMultiplier f g.1, (f.2.fun_mul g.2).ae_eq (killedLoadMultiplier_ae f g.1).symm⟩

private theorem killedLoadProduct_measurable (f : KilledBoundedLoad Q) :
    Measurable (killedLoadProduct f) := by
  have h : Measurable (fun g : KilledBoundedLoad Q => (killedLoadProduct f g).1) :=
    (killedLoadMultiplier f).continuous.measurable.comp measurable_subtype_coe
  exact h.subtype_mk

variable [NeZero d]

/-- At positive discount the sample resolvent maps bounded loads to bounded values. -/
theorem killedResolvent_memLp_top (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (z : Vec d) (r : ℝ) {nu lam : ℝ}
    (hnu : 0 < nu) (hlam : 0 < lam) (f : KilledBoundedLoad (openCube z r)) :
    MemLp (toL2 (killedResolvent hgamma j z r hnu hlam.le f.1)) ∞
      (volume.restrict (openCube z r)) := by
  let hQ := killed_openCube_domain z r
  have hk := killed_anchoredStream_skew hgamma j
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ hnu hk
    (killed_anchoredStream_continuous hgamma j).continuousOn
  have he := (killedResolvent_weak_iff hgamma j z r hnu hlam.le f.1 _).1
    ((killedResolventLinear_weak_iff hQ hnu hlam.le hEll f.1 _).2 rfl)
  rw [← he]
  exact (killedResolventL2_linf hQ hnu hlam (Filter.Eventually.of_forall hk) hEll f.1 f.2).1

/-- The resolvent on bounded loads, at strictly positive discount. -/
@[expose] noncomputable def killedBoundedResolvent (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) : KilledBoundedLoad (openCube z r) :=
  ⟨toL2 (killedResolvent hgamma j z r nu.property lam.property.le f.1),
    killedResolvent_memLp_top hgamma j z r nu.property lam.property f⟩

private theorem killedBoundedResolvent_measurable
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ) (lam : Set.Ioi (0 : ℝ)) :
    Measurable (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r) =>
      killedBoundedResolvent hgamma p.1 z r p.2.1 lam p.2.2) := by
  let Q := openCube z r
  let P := OmegaReg d gamma × Set.Ioi (0 : ℝ) × KilledBoundedLoad Q
  let F (p : P) := (p.1, p.2.1, p.2.2.1)
  have hF : Measurable F := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
  let R (p : OmegaReg d gamma × Set.Ioi (0 : ℝ) × ScalarL2 Q) :=
    killedResolvent hgamma p.1 z r p.2.1.property lam.property.le p.2.2
  have hR : Measurable R := killedResolvent_measurable hgamma z r lam.property.le
  apply killed_measurable_boundedLoad
  change Measurable (toL2 (U := Q) ∘ R ∘ F)
  exact toL2.continuous.measurable.comp (hR.comp hF)

/-- The load of the outermost resolvent in (257). The list holds the
remaining discounts and multipliers in the order written in the paper. -/
@[expose] noncomputable def killedIteratedLoad
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ)) :
    KilledBoundedLoad (openCube z r) →
      List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)) →
        KilledBoundedLoad (openCube z r)
  | f, [] => f
  | f, (l, g) :: tail =>
    killedLoadProduct f (killedBoundedResolvent hgamma j z r nu l
      (killedIteratedLoad hgamma j z r nu g tail))

/-- The iterated killed resolvent of (257), in the Sobolev carrier. -/
@[expose] noncomputable def killedIteratedResolvent
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    ZeroTraceSobolev (openCube z r) :=
  killedResolvent hgamma j z r nu.property lam.property.le
    (killedIteratedLoad hgamma j z r nu f tail).1

/-- The closed-cube representative of the iterated resolvent. -/
@[expose] noncomputable def killedIteratedResolventRep (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    C(closure (openCube z r), ℝ) :=
  let g := killedIteratedLoad hgamma j z r nu f tail
  killedResolventRep hd hgamma j z hr nu.property lam.property.le g.1 g.2

theorem killedIteratedResolventRep_spec (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    let v := killedIteratedResolventRep hd hgamma j z hr nu lam f tail
    (∀ x : closure (openCube z r), (x : Vec d) ∉ openCube z r → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict (openCube z r), ∀ hx : x ∈ closure (openCube z r),
        toL2 (killedIteratedResolvent hgamma j z r nu lam f tail) x = v ⟨x, hx⟩) := by
  let g := killedIteratedLoad hgamma j z r nu f tail
  exact (killedResolventRep_spec hd hgamma j z hr nu.property lam.property.le g.1 g.2 _).2 rfl

private theorem killedIteratedLoad_measurable (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (z : Vec d) (r : ℝ) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    Measurable (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) =>
      killedIteratedLoad hgamma p.1 z r p.2 f tail) := by
  induction tail generalizing f with
  | nil => exact measurable_const
  | cons g tail ih =>
    obtain ⟨l, g⟩ := g
    let P := OmegaReg d gamma × Set.Ioi (0 : ℝ)
    let F (p : P) := (p.1, p.2, killedIteratedLoad hgamma p.1 z r p.2 g tail)
    have hF : Measurable F := measurable_fst.prodMk (measurable_snd.prodMk (ih g))
    let R (p : OmegaReg d gamma × Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)) :=
      killedBoundedResolvent hgamma p.1 z r p.2.1 l p.2.2
    have hR : Measurable R := killedBoundedResolvent_measurable hgamma z r l
    change Measurable (killedLoadProduct f ∘ R ∘ F)
    exact (killedLoadProduct_measurable f).comp (hR.comp hF)

/-- The iterated class is jointly measurable in sample and viscosity. -/
theorem killedIteratedResolvent_measurable (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (z : Vec d) (r : ℝ) (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    Measurable (fun p : OmegaReg d gamma × Set.Ioi (0 : ℝ) =>
      killedIteratedResolvent hgamma p.1 z r p.2 lam f tail) := by
  let P := OmegaReg d gamma × Set.Ioi (0 : ℝ)
  let F (p : P) := (p.1, p.2, (killedIteratedLoad hgamma p.1 z r p.2 f tail).1)
  have hF : Measurable F := measurable_fst.prodMk (measurable_snd.prodMk
    (measurable_subtype_coe.comp (killedIteratedLoad_measurable hgamma z r f tail)))
  let R (p : OmegaReg d gamma × Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r)) :=
    killedResolvent hgamma p.1 z r p.2.1.property lam.property.le p.2.2
  have hR : Measurable R := killedResolvent_measurable hgamma z r lam.property.le
  change Measurable (R ∘ F)
  exact hR.comp hF

/-- The iterated representative is jointly measurable in sample, viscosity and start. -/
theorem killedIteratedResolventRep_measurable_eval (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (z : Vec d) {r : ℝ}
    (hr : 0 < r) (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    Measurable (fun p : (OmegaReg d gamma × Set.Ioi (0 : ℝ)) × closure (openCube z r) =>
      killedIteratedResolventRep hd hgamma p.1.1 z hr p.1.2 lam f tail p.2) := by
  let P := OmegaReg d gamma × Set.Ioi (0 : ℝ)
  let F (p : P) := (p.1, p.2, killedIteratedLoad hgamma p.1 z r p.2 f tail)
  have hF : Measurable F :=
    measurable_fst.prodMk (measurable_snd.prodMk (killedIteratedLoad_measurable hgamma z r f tail))
  let R (p : (OmegaReg d gamma × Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)) ×
      closure (openCube z r)) :=
    killedResolventRep hd hgamma p.1.1 z hr p.1.2.1.property lam.property.le
      p.1.2.2.1 p.1.2.2.property p.2
  have hR : Measurable R := killedResolventRep_measurable_eval hd hgamma z hr lam.property.le
  change Measurable (R ∘ Prod.map F id)
  exact hR.comp (hF.prodMap measurable_id)

end SpontaneousStochasticity.Resolvent
