module

public import SpontaneousStochasticity.BlockExpansion.AffineGroup.Cell
public import SpontaneousStochasticity.BlockExpansion.Interfaces.Estimates
import SpontaneousStochasticity.LocalBlock.NormalizedLoad
import SpontaneousStochasticity.LocalBlock.PhysicalHarmonicComparison
import SpontaneousStochasticity.LocalBlock.CenteredHarmonicBoundary
import SpontaneousStochasticity.Classical.CubeGeometry
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepBoundaryHonest
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # Harmonic comparison with a common random bound -/

@[expose] public section

namespace SpontaneousStochasticity.BlockExpansion.AffineGroup

open MeasureTheory Homogenization Homogenization.Book.Ch02 Pairing
open Interfaces.Dirmean Interfaces.Blocksetup Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

open CoarseObservables LocalBlock Algsuperdiff.Section4.Provider.ExcessDecay

noncomputable abbrev ellipticity [NeZero d] (ν : Set.Ioi (0 : ℝ)) (m j : ℤ)
    (z : Vec d) (b : Bool) (s : Set.Ioi (0 : ℝ)) (ω : ShellSequence d) :=
  relativeCoarseEllipticity (originCube d j) (centeredFamily ν m z b ω) (1/32) s

theorem ell_sq [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    (s : Set.Ioi (0 : ℝ)) {Y : ℝ} (h : relativeCoarseEllipticity Q a (1/32) s ≤ Y) :
    relativeCoarseEllipticity Q a (1/4) s ^ 2 ≤ Y ^ 2 := by
  have hs : 0 < s.val := s.2
  have hn : 0 ≤ relativeCoarseEllipticity Q a (1/4) s :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hs.le)
      (LambdaSq_finite_nonneg Q a (by norm_num) (by norm_num)))
      (mul_nonneg hs.le (inv_nonneg.mpr (lambdaSq_finite_pos Q a (by norm_num) le_rfl).le))
  apply pow_le_pow_left₀ hn
  refine le_trans ?_ h
  exact add_le_add (mul_le_mul_of_nonneg_left
    (LambdaSq_finite_antitone Q a (by norm_num) (by norm_num) le_rfl) (inv_nonneg.mpr hs.le))
    (mul_le_mul_of_nonneg_left (inv_anti₀
      (lambdaSq_finite_pos Q a (show (0:ℝ) < 1/32 by norm_num) le_rfl)
      (lambdaSq_finite_mono Q a (by norm_num) (by norm_num) le_rfl)) hs.le)

theorem nested (x : Vec d) {i j : ℤ} (h : i ≤ j) : cube x i ⊆ cube x j := by
  unfold cube
  rw [Classical.openCube_eq_supBall x (by positivity), Classical.openCube_eq_supBall x (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) h) (by norm_num))

theorem osc_bound (z : Vec d) (j : ℤ) (f : H1Function (cube z j)) {c B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x ∈ cube z j, |f.toFun x - c| ≤ B) :
    normalizedL2On (cube z j) (fun x => f.toFun x - c) ≤ B := by
  let hU := Resolvent.killed_openCube_domain z ((3 : ℝ)^j)
  let : IsFiniteMeasure (volumeMeasureOn (cube z j)) := hU.isFiniteMeasure_restrict_volume
  have hv : volume (cube z j) = ENNReal.ofReal (((3 : ℝ)^j)^d) :=
    Classical.volume_openCube_side z (by positivity)
  exact normalizedL2On_le_of_ae_abs_le (by rw [hv]; exact ENNReal.ofReal_pos.mpr (by positivity))
    (hv.trans_ne ENNReal.ofReal_ne_top) hB (f.memL2.sub (memLp_const c))
    (ae_restrict_of_forall_mem hU.isOpen.measurableSet hf)

theorem energy_real {z : Vec d} {j : ℤ} (f : H1Function (cube z j)) (ν s : ℝ) :
    energy ν s (cube z j) f.grad =
      ENNReal.ofReal (Interfaces.Common.blockNormalizedEnergy ν s (cube z j) f.grad) := by
  unfold energy Interfaces.Common.blockNormalizedEnergy
  rw [spatial_eq z j (g := HilbertVec.ofVec ∘ f.grad) ((HilbertVec.ofVecL d).toContinuousLinearMap.comp_memLp'
    f.grad_memVectorL2), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rfl

theorem parent_energy (hCac : cutoffCaccioppoliStmt) (d : ℕ) (hd : 2 ≤ d) (O L : ℝ)
    (hO : 0 ≤ O) (hL : 0 ≤ L) :
    letI : NeZero d := ⟨by omega⟩
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m j : ℤ), m ≤ j → ∀ β : ℝ, 0 ≤ β → β ≤ 1/4 →
    ∀ (z : Vec d) (b : Bool) (ω : ShellSequence d) (r Y : ℝ),
      0 ≤ r → 1 ≤ Y → r ≤ 2*Y →
      let s := effectiveDiffusivity P hP m ν
      let U := cube z (j+1)
      ellipticity ν m (j+1) z b s ω ≤ Y →
      ∀ (f : H1Function U) (F : Vec d → Vec d), Loaded (coeff ν m b ω) β f F →
        (∀ x ∈ U, |f.toFun x - volumeAverage U f.toFun| ≤ O * (3 : ℝ)^j) →
        loadSize j β s U F ≤ ENNReal.ofReal (L*r) →
        energy ν s (cube z j) f.grad ≤ ENNReal.ofReal (K*Y^3) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, h⟩ := hCac d hd
  refine ⟨C*(O+2*L), by positivity, ?_⟩
  intro γ cstar P hP ν m j hj β hβ hβ' z b ω r Y hr hY hrY s U hZ f F hf ho hF
  have hY₀ := zero_le_one.trans hY
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ)^(j+1))
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  have hm : MemLp (fun x => f.toFun x - volumeAverage U f.toFun) 2 (volume.restrict U) :=
    f.memL2.sub (memLp_const _)
  have he : ENNReal.ofReal ((3 : ℝ)^(-j)) * spatialL2 U
      (fun x => f.toFun x - volumeAverage U f.toFun) ≤ ENNReal.ofReal O := by
    rw [spatial_real _ _ hm, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (osc_bound z (j+1) f (by positivity) ho)
      (by positivity : 0 ≤ (3 : ℝ)^(-j))).trans_eq ?_
    rw [zpow_neg]
    field_simp
  have hz := ell_sq (originCube d (j+1)) (centeredFamily ν m z b ω) s hZ
  refine (h γ cstar P hP ν m j hj β hβ hβ' z b ω f F hf).trans ?_
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hz hC.le))
    (add_le_add he hF)).trans ?_
  rw [← ENNReal.ofReal_add hO (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := mul_le_mul_of_nonneg_left hY hO
  have h2 := mul_le_mul_of_nonneg_left hrY hL
  calc
    _ ≤ C * Y ^ 2 * ((O+2*L)*Y) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1,h2]) (by positivity)
    _ = _ := by ring

/-- A common bound for the harmonic approximation. For a large defect,
the constant equal to the outer average already gives the required error. -/
theorem compare (hCac : cutoffCaccioppoliStmt) (d : ℕ) (hd : 2 ≤ d) (O L : ℝ)
    (hO : 0 ≤ O) (hL : 0 ≤ L) :
    letI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
      (ν : Set.Ioi (0 : ℝ)) (m j : ℤ), m ≤ j → ∀ β : ℝ, 0 < β → β ≤ 1/4 →
    ∀ (z : Vec d) (b : Bool) (ω : ShellSequence d) (r Y : ℝ),
      0 ≤ r → 1 ≤ Y → r ≤ 2*Y →
      let s := effectiveDiffusivity P hP m ν
      let U := cube z (j+1)
      let Q := cube z j
      ellipticity ν m (j+1) z b s ω ≤ Y → defect ν m j z b s ω ≤ r →
      ∀ (f : H1Function U) (F : Vec d → Vec d), Loaded (coeff ν m b ω) β f F →
        ContinuousOn F (closure U) →
        (∀ x ∈ U, |f.toFun x - volumeAverage U f.toFun| ≤ O * (3 : ℝ)^j) →
        loadSize j β s U F ≤ ENNReal.ofReal (L*r) →
        ∃ v : H1Function Q, IsWeaklyHarmonicOn Q v ∧
          (∀ᵐ x ∂volume.restrict Q, |v.toFun x - volumeAverage U f.toFun| ≤ O * (3 : ℝ)^j) ∧
          ((3 : ℝ)^j)⁻¹ * normalizedL2On Q (fun x => f.toFun x - v.toFun x) ≤ C*(r*Y^3) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨K, hK, henergy⟩ := parent_energy hCac d hd O L hO hL
  obtain ⟨B, hB, hfrac⟩ := localBlock_normalizedFractionalLoad d
  obtain ⟨A, hA, hcomp⟩ := localBlock_physicalHarmonicComparison d hd
  refine ⟨O + A*(K+2*B*L), by positivity, ?_⟩
  intro γ cstar P hP ν m j hj β hβ hβ' z b ω r Y hr hY hrY s U Q hZ hD f F hf hc ho hF
  have hQ : Q ⊆ U := nested z (by omega)
  let dom := Resolvent.killed_openCube_domain z ((3 : ℝ)^j)
  let w := f.restrict dom.isOpen hQ
  let c := volumeAverage U f.toFun
  have hw : ∀ x ∈ Q, |w.toFun x - c| ≤ O * (3 : ℝ)^j := fun x hx => ho x (hQ hx)
  have hy : 1 ≤ Y^3 := one_le_pow₀ hY
  have hy' := zero_le_one.trans hY
  by_cases hr' : r ≤ 1
  · have hen := henergy hP ν m j hj β hβ.le hβ' z b ω r Y hr hY hrY hZ f F hf ho hF
    change energy ν s Q w.grad ≤ _ at hen
    rw [energy_real w] at hen
    have hen' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K*Y^3)).mp hen
    obtain ⟨hg, hnorm⟩ := hfrac j j (by omega) β s (L*r) hβ hβ' s.2
      (by positivity) z U F hQ hc hF
    let a := centeredFamily ν m z b ω
    let S := originCube d j
    let q := a.coeffOn S
    have ha (x : Vec d) : q.toCoeffField (x-z) = coeff ν m b ω x := by
      rw [show q.toCoeffField (x-z) = _ from centered_apply ν m z b ω S (x-z), sub_add_cancel]
    have hs : ∀ᵐ x ∂normalizedCubeMeasure S, symmPart (q.toCoeffField x) = scalarMatrix ν.val :=
      Filter.Eventually.of_forall fun x => by
        rw [show q.toCoeffField x = _ from centered_apply ν m z b ω S x]
        exact symmetric _ _ _ _ _
    have heq : IsDivFormWeakSolutionOn (fun x => q.toCoeffField (x-z)) Q w F := by
      have hh := isDivFormWeakSolutionOn_restrict dom.isOpen hQ hf.2
      intro t
      simpa only [ha] using hh t
    obtain ⟨v, hv, ht, he⟩ := hcomp j z q ν s r (K*Y^3) (B*(L*r)) ν.2 s.2 hr hr'
      (by positivity) (by positivity) hs ((root_defect S a s).trans_le hD) w F heq hen' hg hnorm
    refine ⟨v, hv, localBlock_ae_oscillation_le_harmonicReplacement dom v w c _ hv ht
      (ae_restrict_of_forall_mem dom.isOpen.measurableSet hw), he.trans ?_⟩
    calc
      _ ≤ A * (r*(K*Y^3) + 2*(B*(L*r))*Y^3) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hy)) hA
      _ = A * (K+2*B*L) * (r*Y^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hO) (by positivity)
  · let : IsFiniteMeasure (volumeMeasureOn Q) := dom.isFiniteMeasure_restrict_volume
    let v : H1Function Q := H1Function.const c
    have hv (x : Vec d) : v.toFun x = c := H1Function.const_apply c x
    refine ⟨v, ?_, ?_, ?_⟩
    · intro t
      simp only [v, H1Function.grad_const, vecDot_zero_left, integral_zero]
    · exact Filter.Eventually.of_forall fun x => by
        rw [hv, show c = volumeAverage U f.toFun from rfl, sub_self, abs_zero]
        positivity
    · simp only [hv]
      refine (mul_le_mul_of_nonneg_left (osc_bound z j w (by positivity) hw)
        (by positivity : 0 ≤ ((3 : ℝ)^j)⁻¹)).trans ?_
      rw [mul_comm O, inv_mul_cancel_left₀ (by positivity : (3 : ℝ)^j ≠ 0)]
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (le_of_not_ge hr') hy))

end SpontaneousStochasticity.BlockExpansion.AffineGroup
