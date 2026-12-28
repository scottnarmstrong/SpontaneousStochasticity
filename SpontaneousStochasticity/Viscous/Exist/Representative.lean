module

public import SpontaneousStochasticity.Viscous.Data.Analytic
public import SpontaneousStochasticity.Statements.Defs.OpenCube
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolution
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartGreenPotential
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.PartGreenH10
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExcessiveCubeData
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitTimePDEIdentification
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ScalarWeakSolutionRestriction
import SpontaneousStochasticity.FractionalNecas.OpenCube

/-!
# Continuous Dirichlet representatives on centered cubes

The shifted part solution and the Green potential give the continuous zero
extension of the variational solution, including for signed ambient data.
-/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Homogenization MeasureTheory Set Filter
open ZeroTraceSobolev MarkovProcess.Semigroup
open scoped RealInnerProductSpace Topology

noncomputable section

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem viscousCube_domain (z : Vec d) (r : ℝ) :
    IsOpenBoundedConvexDomain (openCube z r) := by
  rw [FractionalNecas.necas_cube_eq_axisCube]
  exact isOpenBoundedConvexDomain_axisCube _ _

private theorem eq_of_shifted_graph_solution {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {a : CoeffField d} {nu Λ lam : ℝ}
    (hnu : 0 < nu) (hEll : IsEllipticFieldOn nu Λ Q a) (hlam : 0 ≤ lam)
    {f : ScalarL2 Q} {u v : ZeroTraceSobolev Q}
    (hu : IsAlphaShiftedWeakSolution a Q lam f u)
    (hv : IsAlphaShiftedWeakSolution a Q lam f v) : u = v := by
  rcases hlam.eq_or_lt with hzero | hpos
  · subst lam
    let B := shiftedBilin hEll 0
    have hform (w : ZeroTraceSobolev Q) : B (u - v) w = 0 := by
      rw [map_sub, sub_apply, shiftedBilin_apply, shiftedBilin_apply,
        hu w, hv w, sub_self]
    have henergy := hform (u - v)
    change shiftedBilin hEll 0 (u - v) (u - v) = 0 at henergy
    rw [shiftedBilin_apply, zero_mul, zero_add] at henergy
    have hgrad := mul_norm_gradient_sq_le_coefficientPairing hEll (u - v)
    rw [henergy] at hgrad
    have hg : gradient (u - v) = 0 := by
      by_contra hne
      have hpos := norm_pos_iff.mpr hne
      exact (not_lt_of_ge hgrad) (mul_pos hnu (sq_pos_of_pos hpos))
    obtain ⟨C, -, hC⟩ := ZeroTraceSobolev.exists_poincare_constant hQ
    have hval := hC (u - v)
    rw [hg, norm_zero, mul_zero] at hval
    have hz : toL2 (u - v) = 0 := norm_eq_zero.mp (le_antisymm hval (norm_nonneg _))
    apply ZeroTraceSobolev.ext
    · simpa only [map_sub, sub_eq_zero] using hz
    · simpa only [map_sub, sub_eq_zero] using hg
  · exact (existsUnique_isAlphaShiftedWeakSolution a hpos hnu hEll f).unique hu hv

private theorem eq_of_shifted_cube_h10 (A : WholeSpaceAnalyticData d) {Q : Set (Vec d)}
    (hQ : IsOpenBoundedConvexDomain Q) {lam : ℝ} (hlam : 0 ≤ lam)
    {F : Vec d → ℝ} (hF : Measurable F) {D : ℝ} (hFD : ∀ y, |F y| ≤ D)
    {u v : H10Function Q}
    (hu : IsScalarForcedWeakSolution A.a Q (fun x => F x - lam * u.toH1Function.toFun x)
      u.toH1Function)
    (hv : IsScalarForcedWeakSolution A.a Q (fun x => F x - lam * v.toH1Function.toFun x)
      v.toH1Function) :
    ofH10Function u = ofH10Function v := by
  have hgraph (w : H10Function Q)
      (hw : IsScalarForcedWeakSolution A.a Q (fun x => F x - lam * w.toH1Function.toFun x)
        w.toH1Function) :
      IsAlphaShiftedWeakSolution A.a Q lam (partDatumL2 hQ hF hFD) (ofH10Function w) := by
    refine isAlphaShiftedWeakSolution_of_isScalarForcedWeakSolution hQ w hw _ ?_
    filter_upwards [partDatumL2_ae hQ hF hFD] with x hx
    rw [sub_add_cancel]
    exact hx
  exact eq_of_shifted_graph_solution hQ A.hnu (partEllipticity A hQ) hlam
    (hgraph u hu) (hgraph v hv)

omit [NeZero d] in
private theorem eq_of_ae_cube_zero {Q : Set (Vec d)} (hQ : IsOpen Q)
    {v w : Vec d → ℝ} (hv : Continuous v) (hw : Continuous w)
    (hv0 : ∀ x ∉ Q, v x = 0) (hw0 : ∀ x ∉ Q, w x = 0)
    (hae : v =ᵐ[volume.restrict Q] w) : v = w := by
  have heq := Measure.eqOn_open_of_ae_eq hae hQ hv.continuousOn hw.continuousOn
  funext x
  by_cases hx : x ∈ Q
  · exact heq hx
  · rw [hv0 x hx, hw0 x hx]

private theorem continuous_partC0Resolvent_cube (A : WholeSpaceAnalyticData d)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : PositiveShift)
    {F : Vec d → ℝ} (hF : Measurable F) {D : ℝ} (hFD : ∀ y, |F y| ≤ D) :
    Continuous (A.partC0Resolvent (viscousCube_domain z r) lam F hF hFD) := by
  have aux (Q : Set (Vec d)) (hQ : IsOpenBoundedConvexDomain Q)
      (heq : Q = axisCube (FractionalNecas.necasCubeCorner z r) r) :
      Continuous (A.partC0Resolvent hQ lam F hF hFD) := by
    subst Q
    obtain ⟨w, hw, hw0, hwae⟩ := exists_continuous_partSolution_zeroExtension A _ hr
      (partEllipticity A hQ) lam hF hFD
    have hae : A.partC0Resolvent hQ lam F hF hFD =ᵐ[volumeMeasureOn _] w :=
      (A.partC0Resolvent_ae hQ lam F hF hFD).trans hwae.symm
    have hOn := Measure.eqOn_open_of_ae_eq hae hQ.isOpen
      (A.continuousOn_partC0Resolvent hQ lam F hF hFD) hw.continuousOn
    have heq : A.partC0Resolvent hQ lam F hF hFD = w := by
      funext x
      by_cases hx : x ∈ axisCube (fun i => z i - r / 2) r
      · exact hOn hx
      · rw [A.partC0Resolvent_of_notMem hQ lam F hF hFD hx, hw0 x hx]
    rwa [heq]
  exact aux _ _ (FractionalNecas.necas_cube_eq_axisCube z r)

private theorem continuous_partGreenPotential_cube (A : WholeSpaceAnalyticData d)
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    {F : Vec d → ℝ} (hF : Measurable F) {D : ℝ} (hD : 0 ≤ D) (hFD : ∀ y, |F y| ≤ D) :
    Continuous (A.partGreenPotential (viscousCube_domain z r) F hF hD hFD) := by
  let hQ := viscousCube_domain z r
  have hlim := A.tendstoUniformlyOn_partShiftResolvent hQ hF hD hFD
  have hunif : TendstoUniformly
      (fun n : ℕ => A.partShiftResolvent hQ F hF hFD ((n : ℝ) + 1)⁻¹)
      (A.partGreenPotential hQ F hF hD hFD) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with n hn x
    by_cases hx : x ∈ openCube z r
    · exact hn x hx
    · rw [A.partShiftResolvent_of_notMem hQ hF hFD _ hx,
        A.partGreenPotential_of_notMem hQ hF hD hFD hx, dist_self]
      exact hε
  refine hunif.continuous (Eventually.of_forall fun n => ?_).frequently
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have heq : A.partShiftResolvent hQ F hF hFD ((n : ℝ) + 1)⁻¹ =
      A.partC0Resolvent hQ ⟨_, hpos⟩ F hF hFD :=
    funext (A.partShiftResolvent_of_pos hQ hF hFD hpos)
  rw [heq]
  exact continuous_partC0Resolvent_cube A z hr _ hF hFD

variable {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (hd : 2 ≤ d)

private def partCubeMap (A : WholeSpaceAnalyticData d)
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (F : Vec d → ℝ) (hF : Measurable F) {D : ℝ} (hFD : ∀ y, |F y| ≤ D) :
    C(Vec d, ℝ) :=
  if hpos : 0 < lam then
    ⟨_, continuous_partC0Resolvent_cube A z hr ⟨lam, hpos⟩ hF hFD⟩
  else
    ⟨_, continuous_partGreenPotential_cube A z hr hF ((abs_nonneg (F 0)).trans (hFD 0)) hFD⟩

private theorem partCubeMap_spec (A : WholeSpaceAnalyticData d)
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (F : Vec d → ℝ) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) :
    let v := partCubeMap A z hr lam F hF hFD
    (∀ x ∉ openCube z r, v x = 0) ∧
      ∃ u : H10Function (openCube z r),
        (u.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x => v x) ∧
        IsScalarForcedWeakSolution A.a (openCube z r)
          (fun x => F x - lam * u.toH1Function.toFun x) u.toH1Function := by
  dsimp only
  let hQ := viscousCube_domain z r
  rcases hlam.eq_or_lt with hzero | hpos
  · subst lam
    simp only [partCubeMap, lt_irrefl, dite_false]
    have hD := (abs_nonneg (F 0)).trans (hFD 0)
    refine ⟨fun x hx => A.partGreenPotential_of_notMem hQ hF hD hFD hx,
      A.partGreenH10 hQ hF hD hFD, ?_, ?_⟩
    · rw [A.partGreenH10_toFun hQ hF hD hFD]
      exact EventuallyEq.rfl
    · simpa only [zero_mul, sub_zero] using
        A.isScalarForcedWeakSolution_partGreenH10 hQ hF hD hFD
  · simp only [partCubeMap, dite_eq_left hpos]
    let mu : PositiveShift := ⟨lam, hpos⟩
    obtain ⟨u, -, hu, hval⟩ := exists_h10Function_alphaShiftedResolvent hQ A.a hpos A.hnu
      (partEllipticity A hQ) (partDatumL2 hQ hF hFD)
    refine ⟨fun x hx => A.partC0Resolvent_of_notMem hQ mu F hF hFD hx, u, ?_, ?_⟩
    · have hae := u.toH1Function.coeFn_toScalarL2
      rw [hval] at hae
      exact hae.symm.trans (A.partC0Resolvent_ae hQ mu F hF hFD).symm
    · refine IsScalarForcedWeakSolution.congr_datum
        (isScalarForcedWeakSolution_sub_alpha_mul_of_isAlphaShiftedWeakSolution u hu) ?_
      filter_upwards [partDatumL2_ae hQ hF hFD] with x hx
      rw [hx]

/-- Bounded measurable scalar loads have a unique continuous Dirichlet representative. -/
theorem existsUnique_viscousCubeRep (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (F : Vec d → ℝ) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) :
    ∃! v : C(Vec d, ℝ),
      (∀ x, x ∉ openCube z r → v x = 0) ∧
      ∃ u : H10Function (openCube z r),
        (u.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x => v x) ∧
        IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a (openCube z r)
          (fun x => F x - lam * u.toH1Function.toFun x) u.toH1Function := by
  let A := viscousAnalyticData hgamma j nu hd
  let hQ := viscousCube_domain z r
  let v := partCubeMap A z hr lam F hF hFD
  have hv := partCubeMap_spec A z hr lam hlam F hF hFD
  obtain ⟨hv₀, u, hu, hweak⟩ := hv
  refine ⟨v, ⟨hv₀, u, hu, hweak⟩, ?_⟩
  rintro w ⟨hw₀, t, ht, htweak⟩
  have hclass := eq_of_shifted_cube_h10 A hQ hlam hF hFD htweak hweak
  have hvalue := congrArg (fun s : ZeroTraceSobolev (openCube z r) => toL2 s) hclass
  simp only [toL2_ofH10Function] at hvalue
  have htval := t.toH1Function.coeFn_toScalarL2
  rw [hvalue] at htval
  apply ContinuousMap.coe_injective
  exact eq_of_ae_cube_zero hQ.isOpen w.continuous v.continuous hw₀ hv₀
    (ht.symm.trans (htval.symm.trans (u.toH1Function.coeFn_toScalarL2.trans hu)))

/-- The ambient continuous representative with zero exterior values. -/
def viscousCubeRep (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (F : Vec d → ℝ) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) : C(Vec d, ℝ) :=
  Classical.choose (existsUnique_viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD)

theorem viscousCubeRep_spec (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (F : Vec d → ℝ) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) :
    let v := viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD
    (∀ x ∉ openCube z r, v x = 0) ∧
      ∃ u : H10Function (openCube z r),
        (u.toH1Function.toFun =ᵐ[volume.restrict (openCube z r)] fun x => v x) ∧
        IsScalarForcedWeakSolution (viscousAnalyticData hgamma j nu hd).a (openCube z r)
          (fun x => F x - lam * u.toH1Function.toFun x) u.toH1Function :=
  (Classical.choose_spec (existsUnique_viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD)).1

private theorem viscousCubeRep_eq_partCubeMap (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (F : Vec d → ℝ) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) :
    viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD =
      partCubeMap (viscousAnalyticData hgamma j nu hd) z hr lam F hF hFD :=
  (existsUnique_viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD).unique
    (viscousCubeRep_spec hgamma j nu hd z hr lam hlam F hF hFD)
    (partCubeMap_spec _ z hr lam hlam F hF hFD)

theorem viscousCubeRep_eq_partC0Resolvent (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : PositiveShift) (F : Vec d → ℝ) (hF : Measurable F)
    {D : ℝ} (hFD : ∀ y, |F y| ≤ D) :
    ⇑(viscousCubeRep hgamma j nu hd z hr lam lam.property.le F hF hFD) =
      (viscousAnalyticData hgamma j nu hd).partC0Resolvent
        (viscousCube_domain z r) lam F hF hFD := by
  rw [viscousCubeRep_eq_partCubeMap]
  rw [partCubeMap, dite_eq_left (show 0 < (lam : ℝ) from lam.property)]
  rfl

theorem viscousCubeRep_eq_partGreenPotential (z : Vec d) {r : ℝ} (hr : 0 < r)
    (F : Vec d → ℝ) (hF : Measurable F)
    {D : ℝ} (hD : 0 ≤ D) (hFD : ∀ y, |F y| ≤ D) :
    ⇑(viscousCubeRep hgamma j nu hd z hr 0 le_rfl F hF hFD) =
      (viscousAnalyticData hgamma j nu hd).partGreenPotential
        (viscousCube_domain z r) F hF hD hFD := by
  rw [viscousCubeRep_eq_partCubeMap]
  simp only [partCubeMap, lt_irrefl, dite_false, ContinuousMap.coe_mk]

/-- Subtracting bounded loads subtracts their continuous Dirichlet representatives. -/
theorem viscousCubeRep_sub (z : Vec d) {r : ℝ} (hr : 0 < r)
    (lam : ℝ) (hlam : 0 ≤ lam) (F G : Vec d → ℝ) (hF : Measurable F) (hG : Measurable G)
    {D B C : ℝ} (hFD : ∀ y, |F y| ≤ D) (hGB : ∀ y, |G y| ≤ B)
    (hFG : ∀ y, |F y - G y| ≤ C) :
    viscousCubeRep hgamma j nu hd z hr lam hlam (fun y => F y - G y) (hF.sub hG) hFG =
      viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD -
        viscousCubeRep hgamma j nu hd z hr lam hlam G hG hGB := by
  let v := viscousCubeRep hgamma j nu hd z hr lam hlam F hF hFD
  let w := viscousCubeRep hgamma j nu hd z hr lam hlam G hG hGB
  obtain ⟨hv₀, u, hu, hweak⟩ := viscousCubeRep_spec hgamma j nu hd z hr lam hlam F hF hFD
  obtain ⟨hw₀, t, ht, htweak⟩ := viscousCubeRep_spec hgamma j nu hd z hr lam hlam G hG hGB
  apply (existsUnique_viscousCubeRep hgamma j nu hd z hr lam hlam _ (hF.sub hG) hFG).unique
    (viscousCubeRep_spec hgamma j nu hd z hr lam hlam _ (hF.sub hG) hFG)
  change (∀ x ∉ openCube z r, (v - w) x = 0) ∧ _
  refine ⟨fun x hx => ?_, u - t, ?_, ?_⟩
  · rw [ContinuousMap.sub_apply, hv₀ x hx, hw₀ x hx, sub_self]
  · filter_upwards [hu, ht] with x hx hy
    change (u.toH1Function - t.toH1Function).toFun x = (v - w) x
    rw [H1Function.sub_toFun, ContinuousMap.sub_apply]
    exact congrArg₂ Sub.sub hx hy
  · change IsScalarForcedWeakSolution _ _
      (fun x => F x - G x - lam * (u.toH1Function - t.toH1Function).toFun x)
      (u.toH1Function - t.toH1Function)
    refine IsScalarForcedWeakSolution.congr_datum
      (IsScalarForcedWeakSolution.sub (partEllipticity (viscousAnalyticData hgamma j nu hd)
        (viscousCube_domain z r)) hweak htweak) ?_
    filter_upwards with x
    rw [H1Function.sub_toFun]
    ring

end

end SpontaneousStochasticity.Viscous
