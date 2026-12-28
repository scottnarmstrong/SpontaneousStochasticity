module

public import SpontaneousStochasticity.Deductions.Graph.Whole
public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
public import SpontaneousStochasticity.Statements.Defs.HasPathGeneratorValue
public import SpontaneousStochasticity.Interfaces.Killedgraph
public import Mathlib.Analysis.Distribution.TestFunction
public import SpontaneousStochasticity.Viscous.Assembly.Law
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Resolvent.Killed.FluxTests
import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Resolvent.Energy
import SpontaneousStochasticity.Viscous.Data.Series
import Homogenization.Sobolev.H1.BasicLemmas

/-! # Unit graph approximation on either generator domain -/

public section

namespace SpontaneousStochasticity.Deductions.Graph

open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form Filter Homogenization
  MarkovProcess MeasureTheory TopologicalSpace ZeroTraceSobolev
open CurrentResults Yaglom Interfaces.Closed Interfaces.Event Interfaces.Oplimit
open Interfaces.Domain Interfaces.Energyform Interfaces.Invariance Interfaces.Killedgraph Interfaces.Scalar
open scoped Distributions ENNReal NNReal Topology

private theorem eventGraph_cube_weak_iff {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (M : ℕ+) (nu : PosReal)
    (f : ScalarL2 (triadicCube d M : Set (Vec d)))
    (w : H10Function (triadicCube d M : Set (Vec d))) :
    let Q := (triadicCube d M : Set (Vec d))
    let a := fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x
    IsAlphaShiftedWeakSolution a Q 1 f (ofH10Function w) ↔
      ∀ phi : 𝓓(triadicCube d M, ℝ),
        (∫ x in Q, (w.toH1Function.toScalarL2 x - f x) * phi x) =
          -(∫ x in Q, vecDot (matVecMul (a x) (w.toH1Function.grad x))
            (fun i => fderiv ℝ (⇑phi) x (basisVec i))) := by
  intro Q a
  have hQ : IsOpenBoundedConvexDomain Q :=
    Resolvent.killed_openCube_domain 0 ((3 : ℝ) ^ M.val)
  rw [Resolvent.killed_weak_lift_iff hQ]
  let g := fun x => f x - w.toH1Function.toFun x
  let F := fun x => matVecMul (a x) (w.toH1Function.grad x)
  have heq (phi : 𝓓(triadicCube d M, ℝ)) :
      (∫ x in Q, (w.toH1Function.toScalarL2 x - f x) * phi x) =
        -(∫ x in Q, g x * phi x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [w.toH1Function.coeFn_toScalarL2] with x hx
    dsimp only [g]
    rw [hx, ← neg_mul, neg_sub]
  constructor
  · intro hw phi
    let test := H10Function.ofContDiff (triadicCube d M).isOpen
      phi.contDiff phi.hasCompactSupport phi.tsupport_subset
    rw [heq phi]
    have ht := hw.2 test
    change (∫ x in Q, vecDot (F x) (fun i => fderiv ℝ (⇑phi) x (basisVec i))) =
      ∫ x in Q, (f x - 1 * w.toH1Function.toFun x) * phi x at ht
    simp only [one_mul] at ht
    exact congrArg Neg.neg ht.symm
  · intro hw
    have hgL2 : MemLp g 2 (volume.restrict Q) :=
      (Lp.memLp f).sub w.toH1Function.memL2
    obtain ⟨_, hEll⟩ := Resolvent.killed_exists_viscous_ellipticity hQ nu.2
      (Viscous.anchoredStream_skew hg j) (Viscous.anchoredStream_continuous hg j).continuousOn
    have hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict Q) :=
      memLp_pi_iff.1 (memVectorL2_matVecMul_of_isEllipticFieldOn hEll
        w.toH1Function.grad_memVectorL2)
    simp only [one_mul]
    refine ⟨hgL2, Resolvent.killed_flux_weak_of_smooth hF hgL2 ?_⟩
    intro test hs hc hsub
    let phi : 𝓓(triadicCube d M, ℝ) := ⟨test, hs, hc, hsub⟩
    exact (neg_injective ((heq phi).symm.trans (hw phi))).symm

private theorem eventGraph_whole_weak_iff {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : PosReal) (f : WholeL2 d) (w : H1Function (Set.univ : Set (Vec d))) :
    let D := Energyform.wholeGradientIso w.gradToHilbertVectorL2
    let a := fun x => nu.1 • (1 : Mat d) + anchoredStream hg j x
    IsWholeSpaceWeakResolvent hg j nu 1 f (w.toScalarL2, D) ↔
      ∀ phi : 𝓓((⊤ : Opens (Vec d)), ℝ),
        (∫ x in (Set.univ : Set (Vec d)), (w.toScalarL2 x - f x) * phi x) =
          -(∫ x in (Set.univ : Set (Vec d)), vecDot (matVecMul (a x) (w.grad x))
            (fun i => fderiv ℝ (⇑phi) x (basisVec i))) := by
  intro D a
  have hgrad := (Energyform.wholeWeakGradient_iff_graph
    (w.toScalarL2, w.gradToHilbertVectorL2)).2 (h1_pair_mem_h1GraphClosedSubmodule w)
  have hae : (fun x => WithLp.ofLp (D x)) =ᵐ[volume] w.grad := by
    have hw := w.coeFn_gradToHilbertVectorL2
    change _ =ᵐ[volume.restrict (Set.univ : Set (Vec d))] _ at hw
    rw [Measure.restrict_univ] at hw
    exact ((Energyform.wholeGradientIso_ae w.gradToHilbertVectorL2).trans hw).mono
      (fun _ hx => congrArg WithLp.ofLp hx)
  have hmem (g : WholeL2 d) : MemLp (⇑g) 2 volume := by
    simpa only [Measure.restrict_univ] using (Lp.memLp g)
  have htest (phi : 𝓓((⊤ : Opens (Vec d)), ℝ)) :
      ((∫ x, w.toScalarL2 x * phi x) +
        (∫ x, vecDot (matVecMul (a x) (WithLp.ofLp (D x)))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i))) = ∫ x, f x * phi x) ↔
      (∫ x, (w.toScalarL2 x - f x) * phi x) =
        -(∫ x, vecDot (matVecMul (a x) (w.grad x))
          (fun i => fderiv ℝ (⇑phi) x (basisVec i))) := by
    have hphi := phi.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
      phi.hasCompactSupport
    have hflux := integral_congr_ae (hae.mono fun x hx =>
      congrArg (fun grad => vecDot (matVecMul (a x) grad)
        (fun i => fderiv ℝ (⇑phi) x (basisVec i))) hx)
    have hleft := integral_sub ((hmem w.toScalarL2).integrable_mul hphi)
      ((hmem f).integrable_mul hphi)
    change (∫ x, w.toScalarL2 x * phi x - f x * phi x) =
      (∫ x, w.toScalarL2 x * phi x) - ∫ x, f x * phi x at hleft
    simp only [sub_mul, hleft, hflux]
    exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩
  constructor
  · intro hw phi
    have ht := hw.2 phi
    simp only [setIntegral_univ]
    exact (htest phi).1 (by simpa only [one_mul] using ht)
  · intro hw
    refine ⟨hgrad, fun phi => ?_⟩
    have ht := (htest phi).2 (by simpa only [setIntegral_univ] using hw phi)
    simpa only [one_mul] using ht

private theorem eventGraph_top_ne_cube {d : ℕ} [NeZero d] (M : ℕ+) :
    (⊤ : Opens (Vec d)) ≠ triadicCube d M := by
  intro h
  have hs : (Set.univ : Set (Vec d)) = openCube 0 ((3 : ℝ) ^ M.val) :=
    congrArg (fun U : Opens (Vec d) => (U : Set (Vec d))) h
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let x : Vec d := fun _ => (3 : ℝ) ^ M.val
  have hx : x ∈ openCube 0 ((3 : ℝ) ^ M.val) := hs ▸ Set.mem_univ x
  have hlt : (3 : ℝ) ^ M.val < 0 + (3 : ℝ) ^ M.val / 2 := (hx i (Set.mem_univ i)).2
  have hp : (0 : ℝ) < (3 : ℝ) ^ M.val := by positivity
  linarith only [hlt, hp]

/-- The weak Dirichlet lifts have a unique value and gradient, with the
unit-discount estimates and the prescribed strong resolvent limit. -/
theorem cube_unit_approx {d : ℕ} [NeZero d] {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (M : ℕ+) (u v : ScalarL2 (triadicCube d M : Set (Vec d)))
    (R : ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ] ScalarL2 (triadicCube d M : Set (Vec d)))
    (hR : isStrongKilledResolventLimit hg k 0 ((3 : ℝ) ^ M.val) ⟨1, one_pos⟩ R)
    (hu : u = R (u - v)) :
    UnitApproximation (anchoredStream hg k) (triadicCube d M) u v := by
  let f := u - v
  have hsol (ν : PosReal) := Resolvent.killedResolvent_exists_weak_lift hg k 0
    ((3 : ℝ) ^ M.val) ν.2 zero_le_one f
  choose w hw hweak using hsol
  have hscalar (ν : PosReal) :
      (w ν).toH1Function.toScalarL2 =
        toL2 (Resolvent.killedResolvent hg k 0 ((3 : ℝ) ^ M.val) ν.2 zero_le_one f) :=
    (toL2_ofH10Function (w ν)).symm.trans (congrArg toL2 (hw ν))
  refine ⟨fun ν => (w ν).toH1Function, ?_, fun ν => ?_⟩
  · have hlim : Tendsto (fun ν : PosReal =>
          toL2 (Resolvent.killedResolvent hg k 0 ((3 : ℝ) ^ M.val) ν.2 zero_le_one f))
        rightZero (𝓝 (R f)) := hR f
    have hu' : u = R f := hu
    rw [← hu'] at hlim
    exact hlim.congr (fun ν => (hscalar ν).symm)
  · have hbounds := Resolvent.killedWeak_l2_bounds
      (Q := openCube (0 : Vec d) ((3 : ℝ) ^ M.val)) ν.2 (lam := 1) one_pos
      (.of_forall (Viscous.anchoredStream_skew hg k)) f (w ν) (hweak ν)
    have hweak' := (Resolvent.killedResolvent_weak_iff hg k 0 ((3 : ℝ) ^ M.val) ν.2
      zero_le_one f _).2 (hw ν)
    refine ⟨⟨fun _ => ⟨w ν, rfl⟩, (eventGraph_cube_weak_iff hg k M ν f (w ν)).1 hweak'⟩,
      ?_, ?_, ?_⟩
    · change ‖(w ν).toH1Function.toScalarL2‖ ≤ ‖f‖
      have h := hbounds.1
      rw [inv_one, one_mul] at h
      exact h
    · change 2 * ν.1 * ‖(w ν).toH1Function.gradToHilbertVectorL2‖ ^ 2 ≤ ‖f‖ ^ 2
      have h := hbounds.2
      norm_num at h
      calc
        2 * ν.1 * ‖(w ν).toH1Function.gradToHilbertVectorL2‖ ^ 2 =
            2 * (ν.1 * ‖(w ν).toH1Function.gradToHilbertVectorL2‖ ^ 2) := mul_assoc _ _ _
        _ ≤ 2 * (1 / 4 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ ≤ ‖f‖ ^ 2 := by nlinarith only [sq_nonneg ‖f‖]
    · intro w' hw'
      obtain ⟨w₀, rfl⟩ := hw'.1 ⟨M, rfl⟩
      have h := (Resolvent.killedResolvent_weak_iff hg k 0 ((3 : ℝ) ^ M.val) ν.2
        zero_le_one f _).1 ((eventGraph_cube_weak_iff hg k M ν f w₀).2 hw'.2)
      have he := h.trans (hw ν).symm
      exact ⟨(toL2_ofH10Function w₀).symm.trans
        ((congrArg toL2 he).trans (toL2_ofH10Function (w ν))),
        (gradient_ofH10Function w₀).symm.trans
          ((congrArg ZeroTraceSobolev.gradient he).trans (gradient_ofH10Function (w ν)))⟩

/-- Step 1 of Lemma 10.9 on the whole space. A weak resolvent pair
determines an H¹ representative and all competitors have the same gradient. -/
theorem whole_unit_approx {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (hI : dissInvarianceIiStmt) (hR : dissResolventStmt) (hD : dissipationStmt)
    (P : ProbabilityMeasure (ShellSequence d))
    {A : Set (ShellSequence d)} (hAreg : A ⊆ OmegaReg d γ)
    (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A)
    (u v : WholeL2 d) (hu : HasPathGeneratorValue (L j) ⊤ u v) :
    UnitApproximation (anchoredStream hg ⟨j.1, hAreg j.2⟩) ⊤ u v := by
  obtain ⟨z, hlim, hz⟩ := whole_unit_pairs hI hR hD hd hg P hAreg L hL j u v hu
  let p (ν : PosReal) := ((z ν).1, Energyform.wholeGradientIso.symm (z ν).2)
  have hp (ν : PosReal) : p ν ∈ h1GraphClosedSubmodule := by
    apply (Energyform.wholeWeakGradient_iff_graph (p ν)).1
    simpa only [p, LinearIsometryEquiv.apply_symm_apply] using (hz ν).1.1
  let w (ν : PosReal) := toH1FunctionOfMemH1Graph (p ν) (hp ν)
  have hval (ν : PosReal) : (w ν).toScalarL2 = (z ν).1 :=
    toH1FunctionOfMemH1Graph_toScalarL2 _ _
  have hgrad (ν : PosReal) :
      (w ν).gradToHilbertVectorL2 = Energyform.wholeGradientIso.symm (z ν).2 :=
    toH1FunctionOfMemH1Graph_gradToHilbertVectorL2 _ _
  have hpair (ν : PosReal) : ((w ν).toScalarL2,
      Energyform.wholeGradientIso (w ν).gradToHilbertVectorL2) = z ν :=
    Prod.ext (hval ν)
      ((congrArg Energyform.wholeGradientIso (hgrad ν)).trans
        (LinearIsometryEquiv.apply_symm_apply _ _))
  refine ⟨w, ?_, fun ν => ?_⟩
  · simp only [hval]
    exact hlim
  · obtain ⟨hweak, hnorm, henergy, huniq⟩ := hz ν
    refine ⟨⟨?_, ?_⟩, hval ν ▸ hnorm, ?_, ?_⟩
    · rintro ⟨M, hM⟩
      exact (eventGraph_top_ne_cube M hM).elim
    · exact (eventGraph_whole_weak_iff hg ⟨j.1, hAreg j.2⟩ ν (u - v) (w ν)).1
        (hpair ν ▸ hweak)
    · rw [hgrad, LinearIsometryEquiv.norm_map]
      exact henergy
    · intro w' hw'
      have hweak' := (eventGraph_whole_weak_iff hg ⟨j.1, hAreg j.2⟩ ν (u - v) w').2 hw'.2
      have h := (huniq _ hweak').trans (hpair ν).symm
      exact ⟨congrArg Prod.fst h, Energyform.wholeGradientIso.injective (congrArg Prod.snd h)⟩

end SpontaneousStochasticity.Deductions.Graph
