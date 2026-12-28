module

public import SpontaneousStochasticity.Deductions.Covariance.Markov
public import SpontaneousStochasticity.Deductions.Covariance.Resolvents
public import SpontaneousStochasticity.Deductions.Covariance.Occupation
public import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Markov.PathRestart
import SpontaneousStochasticity.Interfaces.Markov
import MarkovProcess.Continuity.DenseTimeContinuousExtension
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Algsuperdiff.Assumptions.ShellField.SequenceLaw

/-! # Covariance of the positive-viscosity laws by centered uniqueness -/

public section

namespace SpontaneousStochasticity.Deductions.Covariance

open Homogenization MarkovProcess MeasureTheory Resolvent Scale Set Viscous PathResults
open scoped NNReal ENNReal Distributions

noncomputable section

/-- Lemma 7.1, the closed-cube scaling identity for the Dirichlet resolvent. -/
abbrev killedScalingStmt : Prop :=
  ∀ {d : ℕ} [NeZero d] {γ ν lam : ℝ}
    (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : OmegaReg d γ)
    (z : Vec d) (m : ℤ) (c : Vec d) {r : ℝ} (hr : 0 < r)
    (hν : 0 < ν) (ha : 0 < lam) (f : KilledBoundedLoad (openCube c r)),
    let s : ℝ := (3 : ℝ) ^ m
    let b : ℝ := (3 : ℝ) ^ (-γ * (m : ℝ))
    let T : ℝ := (3 : ℝ) ^ ((2 - γ) * (m : ℝ))
    let j' := Gauge.dilateOmegaReg m (Gauge.translateOmegaReg z j)
    let c' := s⁻¹ • (c - z)
    let r' := r / s
    let hs : 0 < s := zpow_pos (by norm_num) _
    let hr' : 0 < r' := div_pos hr hs
    let hν' : 0 < b * ν := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hν
    let ha' : 0 < T * lam := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ha
    let g := affineCubePullbackLoad z c r hs f
    ∀ y : closure (openCube c' r'),
      killedResolventRep hd hg j c hr hν ha.le f.1 f.2 (affineClosedCubeMap z c r hs y) =
        T * killedResolventRep hd hg j' c' hr' hν' ha'.le g.1 g.2 y

variable {d : ℕ}

/-- Under affine transport, the killed occupations of the source family solve
the target Dirichlet equation. This uses the all-cube characterization once. -/
theorem triadic_occupations (hscale : killedScalingStmt) (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ) (ν : {v : ℝ // 0 < v})
    {L : Family d} (hL : IsViscousPathFamily hg j ν L)
    (z c : Vec d) (m : ℤ) {r : ℝ} (hr : 0 < r) (a : ℝ) (ha : 0 < a) (F : C(Vec d, ℝ)) :
    let s : ℝ := (3 : ℝ) ^ m
    let T : ℝ := (3 : ℝ) ^ ((2 - γ) * (m : ℝ))
    let j' := Gauge.dilateOmegaReg m (Gauge.translateOmegaReg z j)
    let ν' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-γ * (m : ℝ)) * ν.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) ν.2⟩
    let Q' := openCube (s⁻¹ • (c - z)) (r / s)
    let L' := fun x => (L (z + s • x)).map (affinePullbackPath z s T.toNNReal)
    ∃ V, represents Q' ν' a (anchoredStream hg j') F V ∧
      EqOn V (fun x => ∫ w, occupationIntegral Q' a F w ∂(L' x).toMeasure) Q' := by
  intro s T j' ν' Q' L'
  let : NeZero d := ⟨by omega⟩
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hT : 0 < T := Real.rpow_pos_of_pos (by norm_num) _
  let c' := s⁻¹ • (c - z)
  let r' := r / s
  have hr' : 0 < r' := div_pos hr hs
  let G : C(Vec d, ℝ) := F.comp ⟨fun y => s⁻¹ • (y - z), by fun_prop⟩
  let a₀ := T⁻¹ * a
  have ha₀ : 0 < a₀ := mul_pos (inv_pos.mpr hT) ha
  have hdisc : T * a₀ = a := by rw [show a₀ = T⁻¹ * a from rfl, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  have hG (x : Vec d) : G (z + s • x) = F x := by
    change F (s⁻¹ • ((z + s • x) - z)) = F x
    rw [add_comm z, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hload := cubeLoad_pullback z c r hs F G hG
  have hsc := hscale hd hg j z m c hr ν.2 ha₀ (cubeLoad c r G)
  change ∀ y : closure Q',
    killedResolventRep hd hg j c hr ν.2 ha₀.le (cubeLoad c r G).1 (cubeLoad c r G).2
        (affineClosedCubeMap z c r hs y) =
      T * killedResolventRep hd hg j' c' hr' ν'.2 (mul_nonneg hT.le ha₀.le)
        (affineCubePullbackLoad z c r hs (cubeLoad c r G)).1
        (affineCubePullbackLoad z c r hs (cubeLoad c r G)).2 y at hsc
  rw [hload] at hsc
  simp only [hdisc] at hsc
  obtain ⟨V, hV, hVeq⟩ := cube_resolvent_represents hd hg j' ν' c' hr' a ha.le F
  refine ⟨V, hV, fun x hx => ?_⟩
  have hxold := (affine_mem_openCube_iff z c r hs x).2 hx
  have hocc := cube_resolvent_occupation hd hg j ν hL c hr a₀ ha₀.le G (z + s • x) hxold
  have hscx := hsc ⟨x, subset_closure hx⟩
  change killedResolventRep hd hg j c hr ν.2 ha₀.le (cubeLoad c r G).1 (cubeLoad c r G).2
      ⟨z + s • x, subset_closure hxold⟩ = _ at hscx
  rw [hocc, ← hVeq x hx] at hscx
  change V x = ∫ w, occupationIntegral Q' a F w
    ∂((L (z + s • x)).map (affinePullbackPath z s T.toNNReal)).toMeasure
  rw [meanOccupation_triadic γ z c m r a F F.continuous.measurable (L (z + s • x)),
    show (fun y => F (s⁻¹ • (y - z))) = ⇑G from rfl, hscx,
    ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

/-- Proposition 7.8: the family chosen from the construction by smooth approximation
has the stated properties. -/
theorem viscousLaws : viscousLawsStmt := by
  refine ⟨fun d hd γ hg j => ?_, fun d hd γ hg ν => ?_⟩
  · have h := (SpontaneousStochasticity.Viscous.livePathLawFor_constructed hd hg).2 j
    exact ⟨h.1, fun ν => (h.2 ν).2.2⟩
  · have h := SpontaneousStochasticity.Viscous.livePathLawFor_constructed hd hg
    exact ⟨h.1 ν, fun j => ⟨((h.2 j).2 ν).1, ((h.2 j).2 ν).2.1⟩⟩

/-- Lemma 7.9. Affine transport of the viscous family is identified by its
Markov restart and centered killed occupations. -/
theorem viscousPathLaw_affine (hV : viscousLawsStmt) (hscale : killedScalingStmt)
    (hd : 2 ≤ d) {γ : ℝ} (hg : 0 < γ ∧ γ ≤ 1/32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v}) (z : Vec d) (m : ℤ) (x : Vec d) :
    let s : ℝ := (3 : ℝ) ^ m
    let T : ℝ := (3 : ℝ) ^ ((2 - γ) * (m : ℝ))
    let j' := Gauge.dilateOmegaReg m (Gauge.translateOmegaReg z j)
    let ν' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-γ * (m : ℝ)) * ν.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) ν.2⟩
    (livePathLawFor hd hg j ν (z + s • x)).map (affinePullbackPath z s T.toNNReal) =
      livePathLawFor hd hg j' ν' x := by
  intro s T j' ν'
  have hs : 0 < s := zpow_pos (by norm_num) _
  let L := livePathLawFor hd hg j ν
  let L' := fun y => (L (z + s • y)).map (affinePullbackPath z s T.toNNReal)
  have hL : IsViscousPathFamily hg j ν L := ((hV.2 d hd γ hg ν).2 j).1
  obtain ⟨K, hK⟩ := hL.1
  have hm : markovFamily L := ⟨hK.1, hK.2.2.1, Markov.deterministic_restart_of_isStrongMarkovPathFamily hK⟩
  have hm' : markovFamily L' := affine_markovFamily hm z hs.ne' T.toNNReal
  have huniq := (hV.1 d hd γ hg j').2 ν' L' hm'
  have he : L' = livePathLawFor hd hg j' ν' := by
    apply huniq
    intro M a ha f
    let r : ℝ := (3 : ℝ) ^ M.val
    have hr : 0 < r := by dsimp [r]; positivity
    have hQ : openCube (s⁻¹ • (z - z)) ((r * s) / s) = (triadicCube d M : Set (Vec d)) := by
      rw [sub_self, smul_zero, mul_div_cancel_right₀ _ hs.ne']
      rfl
    obtain ⟨V, hrep, hocc⟩ := triadic_occupations hscale hd hg j ν hL z z m
      (mul_pos hr hs) a ha ⟨⇑f, f.continuous⟩
    change represents (openCube (s⁻¹ • (z - z)) ((r * s) / s)) ν' a
      (anchoredStream hg j') (⇑f) V at hrep
    change EqOn V (fun y => ∫ w, occupationIntegral (openCube (s⁻¹ • (z - z)) ((r * s) / s))
      a (⇑f) w ∂(L' y).toMeasure) (openCube (s⁻¹ • (z - z)) ((r * s) / s)) at hocc
    rw [hQ] at hrep hocc
    exact ⟨V, hrep, hocc⟩
  exact congrFun he x

/-- Lemma 7.9, translation covariance. -/
theorem viscousPathLaw_translate (hV : viscousLawsStmt) (hscale : killedScalingStmt)
    (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (z x : Vec d) :
    (livePathLawFor hd hgamma j nu (x + z)).map (affinePullbackPath z 1 1) =
      livePathLawFor hd hgamma (Gauge.translateOmegaReg z j) nu x := by
  have heq : Gauge.dilateOmegaReg 0 (Gauge.translateOmegaReg z j) = Gauge.translateOmegaReg z j :=
    Subtype.ext (Shell.dilate_zero gamma (Gauge.translateOmegaReg z j).1)
  have h := viscousPathLaw_affine hV hscale hd hgamma j nu z 0 x
  simpa only [zpow_zero, Int.cast_zero, mul_zero, Real.rpow_zero,
    Real.toNNReal_one, one_smul, add_comm z x, heq, one_mul] using h

/-- Lemma 7.9, dilation covariance with the rescaled clock and viscosity. -/
theorem viscousPathLaw_dilate (hV : viscousLawsStmt) (hscale : killedScalingStmt)
    (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (l : ℤ) (x : Vec d) :
    let s : ℝ := (3 : ℝ) ^ l
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let nu' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-gamma * (l : ℝ)) * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) nu.2⟩
    (livePathLawFor hd hgamma j nu (s • x)).map (affinePullbackPath 0 s t.toNNReal) =
      livePathLawFor hd hgamma (Gauge.dilateOmegaReg l j) nu' x := by
  have heq : Gauge.translateOmegaReg (0 : Vec d) j = j := by
    apply Subtype.ext
    funext n
    exact Algsuperdiff.Frozen.Assumptions.ShellField.translate_zero (j.1 n)
  simpa only [zero_add, heq] using viscousPathLaw_affine hV hscale hd hgamma j nu 0 l x

end
end SpontaneousStochasticity.Deductions.Covariance
