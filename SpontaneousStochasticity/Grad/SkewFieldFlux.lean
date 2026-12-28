module

public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Blocks.FieldClass
public import SpontaneousStochasticity.Statements.Defs.TriadicCube
public import Homogenization.Ambient.CoefficientFieldHilbert
import SpontaneousStochasticity.Blocks.ValueMoments
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Function.Holder

/-! # Flux of a stationary skew field

The operator at the origin has every finite moment of order at least one.
The stationary flux is a product of that operator with the square-integrable
gradient. For spatial square integrability use local boundedness of each
realized coefficient.
-/

public section

namespace SpontaneousStochasticity.Grad

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
  MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The operator of the stationary skew part at the sample origin. -/
@[expose] noncomputable def shellSkewOperator
    (κ : ShellSequence d → Vec d → Mat d) (ω : ShellSequence d) :
    HilbertVec d →L[ℝ] HilbertVec d :=
  matToHilbertOperator d (κ ω 0)

private theorem norm_matToHilbertOperator_eq (A : Mat d) :
    ‖matToHilbertOperator d A‖ = matrixOperatorNorm A := by
  rfl

private theorem stronglyMeasurable_shell_matrix_operator {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Mat d} (hA : Measurable A) :
    StronglyMeasurable (fun ω => matToHilbertOperator d (A ω)) := by
  let E := HilbertVec d →L[ℝ] HilbertVec d
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : FiniteDimensional ℝ E := ContinuousLinearMap.finiteDimensional
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : SecondCountableTopology E := secondCountable_of_proper
  exact (measurable_matToHilbertOperator hA).stronglyMeasurable

theorem norm_shellSkewOperator_eq_matrixOperatorNorm
    (κ : ShellSequence d → Vec d → Mat d) (ω : ShellSequence d) :
    ‖shellSkewOperator κ ω‖ = matrixOperatorNorm (κ ω 0) :=
  norm_matToHilbertOperator_eq _

theorem stronglyMeasurable_shellSkewOperator_of_measurable_at_origin
    {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    {κ : ShellSequence d → Vec d → Mat d} (hκ : @Measurable _ _ m.1 _ (fun ω => κ ω 0)) :
    @StronglyMeasurable _ _ _ m.1 (shellSkewOperator κ) :=
  @stronglyMeasurable_shell_matrix_operator d _ m.1 _ hκ

theorem stronglyMeasurable_shellSkewOperator
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ) :
    StronglyMeasurable (shellSkewOperator κ) :=
  stronglyMeasurable_shell_matrix_operator ((measurable_pi_apply (0 : Vec d)).comp hκ.1)

theorem inner_shellSkewOperator_self_eq_zero
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ω : ShellSequence d) (x : HilbertVec d) :
    ⟪shellSkewOperator κ ω x, x⟫_ℝ = 0 := by
  let A := κ ω 0
  let y := x.toVec
  have ht := vecDot_matVecMul_transpose y y A
  change vecDot y (matVecMul A.transpose y) = _ at ht
  rw [hκ.2.2.1 ω 0, neg_matVecMul, vecDot_neg_right, vecDot_comm y] at ht
  have hz : vecDot (matVecMul A y) y = 0 := by linarith only [ht]
  rw [shellSkewOperator, matToHilbertOperator_apply, HilbertVec.applyMat_apply,
    HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  exact hz

/-- All the local supremum moments from the source class control its origin. -/
theorem memLp_shellSkewOperator
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    {p : ℝ} (hp : 1 ≤ p) :
    MemLp (shellSkewOperator κ) (ENNReal.ofReal p) P.toMeasure := by
  let U := openCube (0 : Vec d) 1
  have hm : Measurable (fun ω => Blocks.skewSupNorm U (κ ω)) := by
    simpa only [U, zpow_zero] using Blocks.skewSupNorm_measurable_of_continuous
      0 (0 : Vec d) hκ.2.1 (fun x => (measurable_pi_apply x).comp hκ.1)
  have hi : MemLp (fun ω => Blocks.skewSupNorm U (κ ω)) (ENNReal.ofReal p) P.toMeasure :=
    hκ.2.2.2.2.1 p hp
  apply hi.mono (stronglyMeasurable_shellSkewOperator hκ).aestronglyMeasurable
  refine Eventually.of_forall fun ω => ?_
  have hU : IsCompact (closure U) := by
    rw [Classical.closure_openCube_eq_supClosedBall _ zero_lt_one]
    exact isCompact_closedBall _ _
  have hb : BddAbove (Set.range fun x : U => matrixOperatorNorm (κ ω x.1)) := by
    refine (hU.image (ShellField.continuous_matrixOperatorNorm.comp (hκ.2.1 ω))).bddAbove.mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, subset_closure x.2, rfl⟩
  have h₀ : (0 : Vec d) ∈ U := by
    change (0 : Vec d) ∈ openCube 0 1
    rw [Classical.openCube_eq_supBall _ zero_lt_one]
    exact Metric.mem_ball_self (by norm_num)
  rw [shellSkewOperator, norm_matToHilbertOperator_eq]
  exact (le_ciSup hb ⟨0, h₀⟩).trans (le_abs_self _)

/-- The stochastic flux of the supplied stationary vector under the
coefficient with viscosity `ν` and skew field `κ`. -/
@[expose] noncomputable def shellSkewFlux (ν : ℝ)
    (κ : ShellSequence d → Vec d → Mat d) (G : ShellSequence d → HilbertVec d)
    (ω : ShellSequence d) : HilbertVec d :=
  ν • G ω + shellSkewOperator κ ω (G ω)

theorem stronglyMeasurable_shellSkewFlux
    {m : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    {κ : ShellSequence d → Vec d → Mat d} (ν : ℝ) {G : ShellSequence d → HilbertVec d}
    (hK : @StronglyMeasurable _ _ _ m.1 (shellSkewOperator κ))
    (hG : @StronglyMeasurable _ _ _ m.1 G) :
    @StronglyMeasurable _ _ _ m.1 (shellSkewFlux ν κ G) :=
  (hG.const_smul ν).add
    ((ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).continuous₂
      |>.comp_stronglyMeasurable (hK.prodMk hG))

/-- The probability-space flux is in (L^q) for every (1 \le q < 2). -/
theorem memLp_shellSkewFlux
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {G : ShellSequence d → HilbertVec d} (hG : MemLp G 2 P.toMeasure)
    {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) :
    MemLp (shellSkewFlux ν κ G) (ENNReal.ofReal q) P.toMeasure := by
  let r := 2 * q / (2 - q)
  have hr : 1 ≤ r := by
    exact (le_div_iff₀ (sub_pos.mpr hq₂)).2 (by linarith only [hq])
  have ht : Real.HolderTriple r 2 q := by
    refine ⟨?_, zero_lt_one.trans_le hr, zero_lt_two⟩
    dsimp [r]
    have hq₀ : 0 < q := zero_lt_one.trans_le hq
    field_simp [hq₀.ne']
    ring
  let : ENNReal.HolderTriple (ENNReal.ofReal r) 2 (ENNReal.ofReal q) := by
    simpa only [ENNReal.ofReal_ofNat] using ht.ennrealOfReal
  have hK := memLp_shellSkewOperator hκ hr
  have hprod := (ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).memLp_of_bilin
    (ENNReal.ofReal q) hK hG
  exact ((hG.mono_exponent (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq₂.le)
    ).const_smul ν).add hprod

/-- The locally bounded skew field times the stationary (L^2) observable
is locally square integrable on the common triadic exhaustion. -/
theorem ae_memLp_two_shellSkewFlux (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : ℝ) {G : ShellSequence d → HilbertVec d} (hG : Measurable G)
    (hG₂ : MemLp G 2 P.toMeasure) :
    ∀ᵐ ω ∂P.toMeasure, ∀ M : ℕ+,
      MemLp (shellRealization (shellSkewFlux ν κ G) ω) 2 (volumeMeasureOn (triadicCube d M)) := by
  refine ae_all_iff.2 fun M => ?_
  let U : Set (Vec d) := triadicCube d M
  let η := volumeMeasureOn U
  have hside : 0 < (3 : ℝ) ^ (M : ℕ) := by positivity
  have hU : IsCompact (closure U) := by
    change IsCompact (closure (openCube (0 : Vec d) ((3 : ℝ) ^ (M : ℕ))))
    rw [Classical.closure_openCube_eq_supClosedBall _ hside]
    exact isCompact_closedBall _ _
  let : IsFiniteMeasure η := isFiniteMeasure_restrict.mpr (hU.isBounded.subset subset_closure).measure_lt_top.ne
  filter_upwards [ae_memLp_two_shellRealization hP hG hG₂ η] with ω hω
  have hC := (matToHilbertOperator d).continuous.comp (hκ.2.1 ω)
  obtain ⟨C, hbound⟩ := hU.exists_bound_of_continuousOn hC.continuousOn
  have hmG : Measurable (shellRealization G ω) :=
    (measurable_shellRealization hG).comp measurable_prodMk_left
  have he (x : Vec d) : shellSkewOperator κ (ShellField.translateSequence x ω) =
      matToHilbertOperator d (κ ω x) := by
    rw [shellSkewOperator, hκ.2.2.2.1, zero_add]
  have hflux (x : Vec d) : shellRealization (shellSkewFlux ν κ G) ω x =
      ν • shellRealization G ω x + matToHilbertOperator d (κ ω x) (shellRealization G ω x) := by
    change ν • shellRealization G ω x +
      shellSkewOperator κ (ShellField.translateSequence x ω) (shellRealization G ω x) = _
    rw [he]
  have hmeas : StronglyMeasurable (shellRealization (shellSkewFlux ν κ G) ω) := by
    rw [funext hflux]
    exact (hmG.stronglyMeasurable.const_smul ν).add
      ((ContinuousLinearMap.id ℝ (HilbertVec d →L[ℝ] HilbertVec d)).continuous₂
        |>.comp_stronglyMeasurable (hC.stronglyMeasurable.prodMk hmG.stronglyMeasurable))
  apply hω.of_le_mul hmeas.aestronglyMeasurable (c := ‖ν‖ + C)
  filter_upwards [ae_restrict_mem (triadicCube d M).isOpen.measurableSet] with x hx
  let V := shellRealization G ω x
  change ‖shellRealization (shellSkewFlux ν κ G) ω x‖ ≤ (‖ν‖ + C) * ‖V‖
  rw [hflux, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) <|
    ((matToHilbertOperator d (κ ω x)).le_opNorm V).trans
      (mul_le_mul_of_nonneg_right (hbound x (subset_closure hx)) (norm_nonneg _)))

/-- Convert the Hilbert-valued stationary flux to the matrix convention of
the source coefficient (a = 
u I + \kappa). -/
theorem shellSkewFlux_toVec (ν : ℝ) (κ : ShellSequence d → Vec d → Mat d)
    (G : ShellSequence d → HilbertVec d) (ω : ShellSequence d) :
    (shellSkewFlux ν κ G ω).toVec = matVecMul (ν • (1 : Mat d) + κ ω 0) (G ω).toVec := by
  rw [add_matVecMul]
  change ν • (G ω).toVec + (shellSkewOperator κ ω (G ω)).toVec = _
  rw [shellSkewOperator, matToHilbertOperator_apply, HilbertVec.applyMat_apply,
    HilbertVec.toVec_ofVec]
  congr 1
  change _ = (ν • (1 : Mat d)).mulVec _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

end SpontaneousStochasticity.Grad
