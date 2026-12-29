module

public import Comparator.Selection.SolutionBasic
import SpontaneousStochasticity.Statements.QuenchedPathSelection
import SpontaneousStochasticity.Statements.ExistsUniqueViscousPathFamily
import SpontaneousStochasticity.Statements.Gaussian.ExistsShellLaw
import SuperdiffusionAudit.Support.SuperdiffusivityBridge

/-!
# Proof of the statement of Theorem 1.1

The definitions of `Challenge.lean` are compared with those of the library, and the two theorems are deduced from
`SpontaneousStochasticity.quenchedPathSelection`, `existsUniqueViscousPathFamily` and `Gaussian.exists_shellLaw`.
-/

public section

namespace SpontaneousStochasticityComparator
open Algsuperdiff.StatementAudit.Superdiffusivity SuperdiffusionAudit.Support.SDBridge
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Matrix.Norms.Elementwise

variable {d : ℕ}

/-! ## The random flow -/

/-- The library writes the operator norm of a derivative as the supremum over the unit vectors and the number zero. Zero is
attained at the vector zero. -/
private theorem derivDist_eq (D E : MatrixDerivative d) : derivDist D E = matrixDerivativeNorm (D - E) := by
  refine congrArg sSup (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨v, rfl⟩
    exact ⟨some v, rfl⟩
  · rintro ⟨_ | v, rfl⟩
    · refine ⟨⟨0, ?_⟩, ?_⟩
      · simp only [vecNorm, WithLp.toLp_zero, norm_zero, zero_le_one]
      · simp only [matrixOperatorNorm, map_zero, sub_self, norm_zero, matrixDerivativeNormValue]
    · exact ⟨v, rfl⟩

private theorem fderiv_eq (j : ShellField d) (x : Vec d) : fderiv ℝ j x = j.deriv x := (j.2.1 x).fderiv

private theorem regularSample_eq (gamma : ℝ) :
    RegularSample d gamma = SpontaneousStochasticity.OmegaReg d gamma := by
  unfold RegularSample
  simp only [derivDist_eq, fderiv_eq]
  rfl

private theorem stream_eq {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : SpontaneousStochasticity.OmegaReg d gamma) :
    stream j.1 = SpontaneousStochasticity.anchoredStream hg j := rfl

/-- The library's assumption on the law of the shells, for a law which satisfies the assumptions of the statement. -/
private theorem shellLaw (M : Model d) {cstar : ℝ} (hc : 0 < cstar) (h : RealizesCstar d M.P cstar) :
    SpontaneousStochasticity.ShellLaw d M.gamma cstar M.P := by
  let N := toABKModel { M with nu := 1, nu_pos := zero_lt_one }
  exact ⟨N.shellPrefix, N.J1, N.J2, N.J3, N.J4, (realizesCstar_iff_cstar_eq N hc).1 h⟩

/-! ## Markov processes -/

private theorem measurable_eval (t : ℝ≥0) : Measurable fun w : C(ℝ≥0, Vec d) => w t :=
  (continuous_eval_const t).measurable

private theorem isStrongMarkov_of {L : Vec d → PathLaw d} {K : MarkovProcess.SubMarkovKernelSemigroup (Vec d)}
    (h : SpontaneousStochasticity.IsStrongMarkovPathFamily L K) : IsStrongMarkov L := by
  obtain ⟨hm, -, h0, -, hs⟩ := h
  refine ⟨hm, h0, fun x τ hτ A hA => ?_⟩
  have key : (A ∩ {w | τ w < ⊤}) ∩ {w | τ w < ⊤} = A ∩ {w | τ w < ⊤} := by
    rw [Set.inter_assoc, Set.inter_self]
  have hunion : A ∩ {w | τ w < ⊤} = ⋃ n : ℕ, A ∩ {w | τ w ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_and_left, and_congr_right_iff]
    intro _
    constructor
    · intro hw
      lift τ w to ℝ≥0 using hw.ne with s hs
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact ⟨n, WithTop.coe_le_coe.2 hn⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (WithTop.coe_lt_top _)
  have := hs x τ hτ (A ∩ {w | τ w < ⊤}) ⟨?_, fun t => ?_⟩
  · simpa only [key] using! this
  · rw [hunion]
    exact MeasurableSet.iUnion fun n => (le_iSup (fun t : ℝ≥0 => pathHistory (d := d) t) n) _ (hA n)
  · have : (A ∩ {w | τ w < ⊤}) ∩ {w | τ w ≤ t} = A ∩ {w | τ w ≤ t} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
      exact fun _ hw => hw.trans_lt (WithTop.coe_lt_top _)
    rw [this]
    exact hA t

private theorem measurable_toMeasure {L : Vec d → PathLaw d} (h : Measurable L) :
    Measurable fun x => (L x).toMeasure :=
  measurable_subtype_coe.comp h

/-- The laws of the positions satisfy the Chapman--Kolmogorov equations: this is the Markov property at a fixed time. -/
private theorem map_eval_add {L : Vec d → PathLaw d} (h : IsStrongMarkov L) (s t : ℝ≥0) (x : Vec d) :
    (L x).toMeasure.map (fun w => w (s + t)) =
      ((L x).toMeasure.map fun w => w s).bind fun y => (L y).toMeasure.map fun w => w t := by
  have hs := h.2.2 x (fun _ => (s : WithTop ℝ≥0)) (fun u => by simp only [MeasurableSet.const]) Set.univ
    (fun u => by simp only [Set.univ_inter, MeasurableSet.const])
  have htop : {w : C(ℝ≥0, Vec d) | (s : WithTop ℝ≥0) < ⊤} = Set.univ := by
    ext; simp only [WithTop.coe_lt_top, Set.mem_ofPred_eq, Set.mem_univ]
  simp only [htop, Set.univ_inter, Measure.restrict_univ, WithTop.untopD_coe] at hs
  have hL := measurable_toMeasure h.1
  have hshift : Measurable (pathShift (d := d) s) :=
    (ContinuousMap.continuous_precomp _).measurable
  have hLs : Measurable fun w : C(ℝ≥0, Vec d) => (L (w s)).toMeasure := hL.comp (measurable_eval s)
  have hmapt : Measurable fun y => (L y).toMeasure.map fun w => w t :=
    (Measure.measurable_map _ (measurable_eval t)).comp hL
  calc (L x).toMeasure.map (fun w => w (s + t))
      = ((L x).toMeasure.map (pathShift s)).map (fun w => w t) :=
        (Measure.map_map (measurable_eval t) hshift).symm
    _ = ((L x).toMeasure.bind fun w => (L (w s)).toMeasure).map (fun w => w t) := by rw [← hs]
    _ = _ := by
        ext B hB
        rw [Measure.map_apply (measurable_eval t) hB,
          Measure.bind_apply (measurable_eval t hB) hLs.aemeasurable,
          Measure.bind_apply hB hmapt.aemeasurable,
          lintegral_map (f := fun y => ((L y).toMeasure.map fun w => w t) B)
            ((Measure.measurable_coe hB).comp hmapt) (measurable_eval s)]
        exact lintegral_congr fun w => (Measure.map_apply (measurable_eval t) hB).symm

/-- The transition semigroup of a strong Markov process. -/
private noncomputable def semigroup {L : Vec d → PathLaw d} (h : IsStrongMarkov L) :
    MarkovProcess.SubMarkovKernelSemigroup (Vec d) where
  kernel t := ⟨fun x => (L x).toMeasure.map fun w : C(ℝ≥0, Vec d) => w t,
    (Measure.measurable_map _ (measurable_eval t)).comp (measurable_toMeasure h.1)⟩
  measurable_kernel := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    let κ : Kernel (ℝ≥0 × Vec d) C(ℝ≥0, Vec d) :=
      ⟨fun p => (L p.2).toMeasure, (measurable_toMeasure h.1).comp measurable_snd⟩
    have : IsMarkovKernel κ := ⟨fun p => (L p.2).prop⟩
    have hB' : MeasurableSet {q : (ℝ≥0 × Vec d) × C(ℝ≥0, Vec d) | q.2 q.1.1 ∈ B} := by
      have hc : Continuous fun q : C(ℝ≥0, Vec d) × ℝ≥0 => q.1 q.2 := continuous_eval
      exact (hc.measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))) hB
    have key : (fun p : ℝ≥0 × Vec d => ((L p.2).toMeasure.map fun w => w p.1) B) = fun p =>
        κ p (Prod.mk p ⁻¹' {q : (ℝ≥0 × Vec d) × C(ℝ≥0, Vec d) | q.2 q.1.1 ∈ B}) :=
      funext fun p => Measure.map_apply (measurable_eval p.1) hB
    exact key ▸ Kernel.measurable_kernel_prodMk_left (κ := κ) hB'
  kernel_zero := by
    ext x B hB
    have hae : (fun w : C(ℝ≥0, Vec d) => w 0) =ᵐ[(L x).toMeasure] fun _ => x := by
      have h1 := h.2.1 x
      have hm : MeasurableSet {w : C(ℝ≥0, Vec d) | w 0 = x} := measurable_eval 0 (measurableSet_singleton x)
      exact (prob_compl_eq_zero_iff hm).2 h1
    change ((L x).toMeasure.map fun w => w 0) B = Kernel.id x B
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul, Kernel.id_apply]
  kernel_add s t := by
    ext1 x
    rw [Kernel.comp_apply]
    exact map_eval_add h s t x
  isSubMarkovKernel t x := by
    change ((L x).toMeasure.map fun w => w t) Set.univ ≤ 1
    rw [Measure.map_apply (measurable_eval t) MeasurableSet.univ]
    exact prob_le_one

private theorem isStrongMarkovPathFamily {L : Vec d → PathLaw d} (h : IsStrongMarkov L) :
    SpontaneousStochasticity.IsStrongMarkovPathFamily L (semigroup h) := by
  refine ⟨h.1, fun t x => ?_, h.2.1, fun t x => rfl, fun x τ hτ A hA => h.2.2 x τ hτ A hA.2⟩
  change ((L x).toMeasure.map fun w => w t) Set.univ = 1
  rw [Measure.map_apply (measurable_eval t) MeasurableSet.univ]
  exact measure_univ

private theorem hasFellerTransitions {L : Vec d → PathLaw d} {K : MarkovProcess.SubMarkovKernelSemigroup (Vec d)}
    (h : SpontaneousStochasticity.IsStrongMarkovPathFamily L K) (hK : K.IsFellerKernelSemigroup) :
    HasFellerTransitions fun x => (L x).toMeasure := by
  obtain ⟨hC, hcont⟩ := hK
  refine fun f => ⟨fun t => K.c0Operator hC t f, fun t x => ?_, hcont f⟩
  change ∫ y, f y ∂K t x = _
  rw [← h.2.2.2.1 t x]
  exact integral_map (measurable_eval t).aemeasurable f.continuous.aestronglyMeasurable

/-! ## The Dirichlet problem -/

private abbrev cube (z : Vec d) (r : ℝ) : Set (Vec d) := SpontaneousStochasticity.openCube z r

/-- In the library the parameter of a cube is the side length. -/
private theorem openCube_eq (z : Vec d) (r : ℝ) : openCube z r = cube z (2 * r) := by
  ext x
  simp only [openCube, SpontaneousStochasticity.openCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff,
    Set.mem_Ioo, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem measurableSet_cube (z : Vec d) (r : ℝ) : MeasurableSet (cube z r) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private theorem isFiniteMeasure_cube (z : Vec d) (r : ℝ) :
    IsFiniteMeasure ((volume : Measure (Vec d)).restrict (cube z r)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, cube, SpontaneousStochasticity.openCube, Real.volume_pi_Ioo]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

private theorem weak_iff {a : Vec d → Mat d} {z : Vec d} {r lam : ℝ} {f F : Vec d → ℝ}
    (hf : ContinuousOn f (cube z r)) (hb : ∃ M : ℝ, ∀ x ∈ cube z r, |f x| ≤ M)
    (hF : ∀ x ∈ cube z r, F x = f x) (u : H10Function (cube z r)) :
    IsResolventSolutionOn a (cube z r) lam f u ↔
      DivergenceFormProcess.Form.IsScalarForcedWeakSolution a (cube z r)
        (fun x => F x - lam * u.toH1Function.toFun x) (toRepoH1 u.toH1Function) := by
  have hQ := measurableSet_cube z r
  have := isFiniteMeasure_cube z r
  obtain ⟨M, hM⟩ := hb
  have hfL : MemLp f 2 (volume.restrict (cube z r)) :=
    MemLp.of_bound (hf.aestronglyMeasurable hQ) M (ae_restrict_of_forall_mem hQ hM)
  have hFL : MemLp F 2 (volume.restrict (cube z r)) :=
    hfL.ae_eq (ae_restrict_of_forall_mem hQ fun x hx => (hF x hx).symm)
  have hu : MemLp u.toH1Function.toFun 2 (volume.restrict (cube z r)) := u.toH1Function.memL2
  have key (φ : H10Function (cube z r)) :
      ∫ x in cube z r, (F x - lam * u.toH1Function.toFun x) * φ.toH1Function.toFun x =
        (∫ x in cube z r, f x * φ.toH1Function.toFun x) -
          lam * ∫ x in cube z r, u.toH1Function.toFun x * φ.toH1Function.toFun x := by
    have hφ : MemLp φ.toH1Function.toFun 2 (volume.restrict (cube z r)) := φ.toH1Function.memL2
    rw [← integral_const_mul]
    refine Eq.trans (setIntegral_congr_fun hQ fun x hx => ?_)
      (integral_sub (hfL.integrable_mul hφ) ((hu.integrable_mul hφ).const_mul lam))
    simp only [hF x hx]
    ring
  constructor
  · refine fun h => ⟨hFL.sub (hu.const_mul lam), fun φ => ?_⟩
    have h1 := h (ofRepoH10 φ)
    have h2 := key (ofRepoH10 φ)
    exact (by linarith : (∫ x in cube z r, vecDot (matVecMul (a x) (u.toH1Function.grad x))
      ((ofRepoH10 φ).toH1Function.grad x)) = _).trans h2.symm
  · intro h φ
    have h1 : (∫ x in cube z r, vecDot (matVecMul (a x) (u.toH1Function.grad x))
      (φ.toH1Function.grad x)) = _ := (h.2 (toRepoH10 φ)).trans (key φ)
    linarith

private theorem killed_congr {Q : Set (Vec d)} {f F : Vec d → ℝ} (hF : ∀ x ∈ Q, F x = f x) (lam : ℝ)
    (w : C(ℝ≥0, Vec d)) :
    ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < exitTime Q w}, Real.exp (-lam * t) * F (w t.toNNReal) =
      ∫ t in {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < exitTime Q w}, Real.exp (-lam * t) * f (w t.toNNReal) := by
  refine setIntegral_congr_fun
    (measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)) fun t ht => ?_
  have hw : w t.toNNReal ∈ Q := by
    by_contra hn
    have hle : exitTime Q w ≤ ENNReal.ofReal t := sInf_le ⟨t.toNNReal, rfl, hn⟩
    exact absurd hle (not_le.2 ht.2)
  simp only [hF _ hw]

open Classical in
private theorem isDiffusion_iff {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : SpontaneousStochasticity.OmegaReg d gamma) (nu : Viscosity) (L : Vec d → PathLaw d) :
    IsDiffusion (coefficient nu j.1) L ↔ SpontaneousStochasticity.IsViscousPathFamily hg j nu L := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨⟨semigroup hs, isStrongMarkovPathFamily hs⟩, fun z r hr => ?_⟩
    have hz := h z (r / 2) (half_pos hr)
    have hcube : openCube z (r / 2) = cube z r := by rw [openCube_eq, mul_div_cancel₀ r two_ne_zero]
    dsimp only at hz
    rw [hcube] at hz
    refine ⟨hz.1, fun lam hlam f => ?_⟩
    let F : Vec d → ℝ := fun x => if hx : x ∈ cube z r then f ⟨x, hx⟩ else 0
    have hF : ContinuousOn F (cube z r) := by
      refine continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x => ?_)
      have hx : (x : Vec d) ∈ cube z r := x.2
      change f x = F x
      simp only [F, hx, dite_true]
    have hb : ∃ M : ℝ, ∀ x ∈ cube z r, |F x| ≤ M := by
      refine ⟨‖f‖, fun x hx => ?_⟩
      simp only [F, hx, dite_true]
      exact f.norm_coe_le_norm ⟨x, hx⟩
    obtain ⟨u, v, hu, hvc, hv0, hae, hv⟩ := hz.2 lam hlam F hF hb
    refine ⟨toRepoH10 u, ⟨(closure (cube z r)).domRestrict v, continuousOn_iff_continuous_domRestrict.1 hvc⟩,
      fun x hx => hv0 x hx, ?_, (weak_iff hF hb (fun _ _ => rfl) u).1 hu, fun x hx => hv x hx⟩
    filter_upwards [hae] with x hx _
    exact hx
  · rintro ⟨⟨K, hK⟩, h⟩
    refine ⟨isStrongMarkov_of hK, fun z s hs => ?_⟩
    obtain ⟨r, hr⟩ : ∃ r, r = 2 * s := ⟨_, rfl⟩
    dsimp only
    rw [openCube_eq, ← hr]
    have hz := h z r (by linarith)
    refine ⟨hz.1, fun lam hlam f hf hb => ?_⟩
    obtain ⟨M, hM⟩ := hb
    let G : BoundedContinuousFunction (cube z r) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup ((cube z r).domRestrict f)
        (continuousOn_iff_continuous_domRestrict.1 hf) M fun x => hM x x.2
    let F : Vec d → ℝ := fun x => if hx : x ∈ cube z r then G ⟨x, hx⟩ else 0
    have hF : ∀ x ∈ cube z r, F x = f x := fun x hx => by
      simp only [F, hx, dite_true]
      rfl
    obtain ⟨u, v, hv0, hae, hu, hv⟩ := hz.2 lam hlam G
    let V : Vec d → ℝ := fun x => if hx : x ∈ closure (cube z r) then v ⟨x, hx⟩ else 0
    have hV : ∀ (x : Vec d) (hx : x ∈ closure (cube z r)), V x = v ⟨x, hx⟩ := fun x hx => by
      simp only [V, hx, dite_true]
    refine ⟨ofRepoH10 u, V, (weak_iff hf ⟨M, hM⟩ hF (ofRepoH10 u)).2 hu, ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · refine continuousOn_iff_continuous_domRestrict.2 (v.continuous.congr fun x => ?_)
      exact (hV x x.2).symm
    · by_cases hx' : x ∈ closure (cube z r)
      · exact (hV x hx').trans (hv0 ⟨x, hx'⟩ hx)
      · simp only [V, hx', dite_false]
    · filter_upwards [hae, ae_restrict_mem (measurableSet_cube z r)] with x hx hxQ
      exact (hx (subset_closure hxQ)).trans (hV x _).symm
    · refine ((hV x (subset_closure hx)).trans (hv x hx)).trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
      exact killed_congr hF lam w

/-! ## Convergence of the laws -/

private theorem tendsto_of_levyProkhorovDist {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] {L : Vec d → ProbabilityMeasure Ω} (hL : Continuous L)
    {V : Viscosity → Vec d → ProbabilityMeasure Ω}
    (h : ∀ E : Set (Vec d), IsCompact E → ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
      ∀ nu : Viscosity, nu.1 < delta → ∀ x ∈ E, levyProkhorovDist (V nu x).toMeasure (L x).toMeasure < eps)
    (x₀ : Vec d) :
    Tendsto (fun p : Viscosity × Vec d => V p.1 p.2) (comap Subtype.val (𝓝 (0 : ℝ)) ×ˢ 𝓝 x₀) (𝓝 (L x₀)) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Ω)
  refine e.isInducing.tendsto_nhds_iff.2 (Metric.tendsto_nhds.2 fun eps heps => ?_)
  obtain ⟨delta, hdelta, hV⟩ := h (Metric.closedBall x₀ 1) (isCompact_closedBall x₀ 1) (eps / 2) (half_pos heps)
  have h1 : ∀ᶠ nu : Viscosity in comap Subtype.val (𝓝 (0 : ℝ)), nu.1 < delta :=
    preimage_mem_comap (Iio_mem_nhds hdelta)
  have h2 : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.closedBall x₀ 1 ∧ dist (e (L x)) (e (L x₀)) < eps / 2 :=
    Eventually.and (Metric.closedBall_mem_nhds x₀ one_pos)
      (Metric.tendsto_nhds.1 ((e.continuous.comp hL).tendsto x₀) (eps / 2) (half_pos heps))
  filter_upwards [h1.prod_mk h2] with p hp
  have h3 : dist (e (V p.1 p.2)) (e (L p.2)) < eps / 2 := hV p.1 hp.1 p.2 hp.2.1
  calc dist (e (V p.1 p.2)) (e (L x₀)) ≤ dist (e (V p.1 p.2)) (e (L p.2)) + dist (e (L p.2)) (e (L x₀)) :=
        dist_triangle _ _ _
    _ < eps := by linarith [hp.2.2]

/-! ## The theorems -/

theorem pathSelection (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧
      ∀ M : Model d, M.gamma ≤ gamma0 → RealizesCstar d M.P cstar →
        (∀ j ∈ RegularSample d M.gamma, ∀ nu : Viscosity,
          ∃! V : Vec d → PathLaw d, IsDiffusion (coefficient nu j) V) ∧
        ∃ (A : Set (ShellSeq d)) (L : A → Vec d → PathLaw d),
          A ⊆ RegularSample d M.gamma ∧ MeasurableSet A ∧ M.P.toMeasure A = 1 ∧
          (∀ j j' : ShellSeq d, (∀ n x, j' n x = -j n x) → (j' ∈ A ↔ j ∈ A)) ∧
          Measurable[_, borel (PathLaw d)] (fun p : A × Vec d => L p.1 p.2) ∧
          ∀ j : A,
            Continuous (L j) ∧ IsStrongMarkov (L j) ∧
            HasFellerTransitions (fun x => (L j x).toMeasure) ∧
            (∀ V : Viscosity → Vec d → PathLaw d,
              (∀ nu, IsDiffusion (coefficient nu j.1) (V nu)) →
              ∀ x₀ : Vec d, Tendsto (fun p : Viscosity × Vec d => V p.1 p.2)
                (comap Subtype.val (𝓝 (0 : ℝ)) ×ˢ 𝓝 x₀) (𝓝 (L j x₀))) ∧
            (∀ (x : Vec d) (T : ℝ≥0), 0 < T → ∀ w₀ : C(ℝ≥0, Vec d),
              (L j x).toMeasure {w | ∀ t ≤ T, w t = w₀ t} = 0) ∧
            ∀ x y : Vec d, (L j x).toMeasure {w | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0 := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, one_pos, fun M => absurd M.dimension hd⟩
  obtain ⟨gamma0, hmain⟩ := SpontaneousStochasticity.quenchedPathSelection d hd cstar hcstar
  refine ⟨gamma0.1, gamma0.2.1, fun M hM hc => ?_⟩
  have hg : 0 < M.gamma ∧ M.gamma ≤ (1 : ℝ) / 32 := ⟨M.gamma_pos, hM.trans gamma0.2.2⟩
  have huniq (j : SpontaneousStochasticity.OmegaReg d M.gamma) (nu : Viscosity) :
      ∃! V : Vec d → PathLaw d, IsDiffusion (coefficient nu j.1) V := by
    simp only [isDiffusion_iff hg j nu]
    exact SpontaneousStochasticity.existsUniqueViscousPathFamily hd hg j nu
  obtain ⟨viscous, hviscous, A, hA, L, hsign, hmeas, hprob, hjoint, hL⟩ :=
    hmain M.gamma ⟨M.gamma_pos, hM⟩ M.P (shellLaw M hcstar hc)
  refine ⟨fun j hj nu => huniq ⟨j, regularSample_eq M.gamma ▸ hj⟩ nu, A, L, regularSample_eq M.gamma ▸ hA, hmeas, hprob, fun j j' hj => ?_, hjoint, fun j => ?_⟩
  · have : j' = Algsuperdiff.Frozen.Assumptions.ShellField.negateSequence j :=
      shellSeq_ext fun n x => (hj n x).trans (neg_one_smul ℝ _).symm
    rw [this]
    exact hsign j
  · obtain ⟨hcont, ⟨K, hK, hFeller⟩, hconv, hpath, hpoint⟩ := hL j
    refine ⟨hcont, isStrongMarkov_of hK, hasFellerTransitions hK hFeller, fun V hV => ?_, fun x T hT w₀ => ?_, hpoint⟩
    · have hVe : V = viscous ⟨j.1, hA j.2⟩ := funext fun nu =>
        (huniq ⟨j.1, hA j.2⟩ nu).unique (hV nu) ((isDiffusion_iff hg _ nu _).2 (hviscous _ nu))
      rw [hVe]
      exact @tendsto_of_levyProkhorovDist d C(ℝ≥0, Vec d) (TopologicalSpace.metrizableSpaceMetric _) _ _ _
        (L j) hcont _ hconv
    · have hsub : {w : C(ℝ≥0, Vec d) | ∀ t ≤ T, w t = w₀ t} ⊆
          {w | ∀ t : Set.Icc (0 : ℝ≥0) T, w t.1 = w₀.restrict (Set.Icc 0 T) t} := by
        intro w hw t
        exact hw t.1 t.2.2
      exact measure_mono_null hsub (hpath x T hT _)

theorem assumptions_satisfiable (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ 1 / 4 →
        ∃ M : Model d, M.gamma = gamma ∧ RealizesCstar d M.P cstar := by
  obtain ⟨c0, hc0, h⟩ := SpontaneousStochasticity.Gaussian.exists_shellLaw d hd
  refine ⟨c0, hc0, fun cstar hc hle gamma hg hg4 => ?_⟩
  obtain ⟨P, hpre, j1, j2, j3, j4, hcs⟩ := h cstar hc hle gamma hg hg4
  let N : Algsuperdiff.Section3.ABKModel d :=
    { nu := 1, nu_pos := zero_lt_one, gamma := gamma, P := P, shellPrefix := hpre, J1 := j1, J2 := j2, J3 := j3, J4 := j4 }
  exact ⟨ofABKModel N, rfl, (realizesCstar_iff_cstar_eq N hc).2 hcs⟩

end SpontaneousStochasticityComparator
