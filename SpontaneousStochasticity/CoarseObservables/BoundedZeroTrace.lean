module

public import Homogenization.Sobolev.PotentialSolenoidalL2Realization
import Homogenization.Sobolev.W1p.ZeroExtensionGraph
import Homogenization.Sobolev.MatchedPair.ScaledPoincare

/-! # Closed zero-trace gradients on bounded open domains

Zero extension to an enclosing cube supplies the coercive bound. Closure of
the Sobolev graph is verified with compactly supported approximants from the
original open set.
-/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization MeasureTheory Filter
open Homogenization.PotentialSolenoidalL2Data
open scoped ENNReal Topology

variable {d : ℕ} [NeZero d] {U : Set (Vec d)}

private theorem bounded_h10_poincare (hU : IsOpen U) (hB : IsBoundedDomain U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H10Function U,
      ‖u.toH1Function.toScalarL2‖ ≤ C * ‖u.toH1Function.gradToHilbertVectorL2‖ := by
  obtain ⟨R, _, hR⟩ := hB
  obtain ⟨n : ℕ, hn⟩ := pow_unbounded_of_one_lt (2 * R) (by norm_num : (1 : ℝ) < 3)
  let V := openCubeSet (originCube d (n : ℤ))
  have hUV : U ⊆ V := by
    intro x hx
    dsimp [V]
    rw [mem_openCubeSet_originCube_iff, zpow_natCast]
    intro i
    exact ⟨by linarith only [hn, neg_abs_le (x i), hR x hx i],
      by linarith only [hn, le_abs_self (x i), hR x hx i]⟩
  have hV : IsOpenBoundedConvexDomain V :=
    isOpenBoundedConvexDomain_openCubeSet _
  obtain ⟨C, hC, hP⟩ := H10Function.exists_poincare_constant_of_isOpenBoundedConvexDomain hV
  refine ⟨C * d, by positivity, fun u => ?_⟩
  let v := u.extendByZeroToOpenSuperset hU.measurableSet hV.isOpen hUV
  have he (f : Vec d → ℝ) : eLpNorm (U.indicator f) 2 (volumeMeasureOn V) =
      eLpNorm f 2 (volumeMeasureOn U) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet]
    unfold volumeMeasureOn
    rw [Measure.restrict_restrict_of_subset hUV]
  have hv : ‖v.toH1Function.toScalarL2‖ = ‖u.toH1Function.toScalarL2‖ := by
    rw [norm_toScalarL2_eq, norm_toScalarL2_eq]
    exact congrArg ENNReal.toReal (he u.toH1Function.toFun)
  have hg : v.toH1Function.gradientCoordL2NormSum = u.toH1Function.gradientCoordL2NormSum := by
    unfold H1Function.gradientCoordL2NormSum
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_gradCoordToScalarL2_eq, norm_gradCoordToScalarL2_eq]
    apply congrArg ENNReal.toReal
    rw [← he (fun x => u.toH1Function.grad x i)]
    congr 1
    funext x
    change (U.indicator u.toH1Function.grad x) i = _
    by_cases hx : x ∈ U <;> simp [hx]
  calc
    _ = ‖v.toH1Function.toScalarL2‖ := hv.symm
    _ ≤ C * v.toH1Function.gradientCoordL2NormSum := hP v
    _ = C * u.toH1Function.gradientCoordL2NormSum := by rw [hg]
    _ ≤ C * ((d : ℝ) * ‖u.toH1Function.gradToHilbertVectorL2‖) :=
      mul_le_mul_of_nonneg_left (u.toH1Function.gradientCoordL2NormSum_le.trans
        (mul_le_mul_of_nonneg_left u.toH1Function.norm_gradToVectorL2_le_norm_gradToHilbertVectorL2
          (Nat.cast_nonneg d))) hC
    _ = _ := by ring

omit [NeZero d] in
private theorem scalarL2_edist_eq {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volumeMeasureOn U)) (hg : MemLp g 2 (volumeMeasureOn U)) :
    edist (hf.toLp f) (hg.toLp g) =
      eLpNorm (fun x => f x - g x) 2 (volumeMeasureOn U) := by
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  exact congrArg₂ (· - ·) hx hy

omit [NeZero d] in
private theorem cutoff_gradient_coord_edist_le (u v : H1Function U) (i : Fin d) :
    edist (u.gradCoordToScalarL2 i) (v.gradCoordToScalarL2 i) ≤
      edist u.gradToHilbertVectorL2 v.gradToHilbertVectorL2 := by
  change edist ((u.grad_memL2 i).toLp _) ((v.grad_memL2 i).toLp _) ≤ _
  rw [scalarL2_edist_eq (u.grad_memL2 i) (v.grad_memL2 i), Lp.edist_def]
  have h :
      eLpNorm (fun x => u.grad x i - v.grad x i) 2 (volumeMeasureOn U) ≤
        eLpNorm (fun x => HilbertVec.ofVec (u.grad x - v.grad x)) 2 (volumeMeasureOn U) := by
    refine eLpNorm_mono_ae
      ((u.grad_memL2 i).aestronglyMeasurable.sub (v.grad_memL2 i).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    exact (norm_le_pi_norm (u.grad x - v.grad x) i).trans (HilbertVec.norm_le_norm_ofVec _)
  apply h.trans_eq
  apply eLpNorm_congr_ae
  filter_upwards [u.coeFn_gradToHilbertVectorL2, v.coeFn_gradToHilbertVectorL2] with x hx hy
  simp [Pi.sub_apply, hx, hy, hilbertifyVecField]

omit [NeZero d] in
private theorem bounded_h10_graph_realization (hU : IsOpen U)
    {z : ScalarL2 U × HilbertVectorL2 U}
    (hz : z ∈ (h10GraphClosedSubmodule U).toSubmodule) :
    ∃ u : H10Function U, u.toH1Function.toScalarL2 = z.1 ∧
      u.toH1Function.gradToHilbertVectorL2 = z.2 := by
  classical
  have hzH1 := h10GraphClosedSubmodule_le_h1GraphClosedSubmodule (U := U) hz
  let v := toH1FunctionOfMemH1Graph (U := U) z hzH1
  have hv := toH1FunctionOfMemH1Graph_toScalarL2 (U := U) z hzH1
  have hv' := toH1FunctionOfMemH1Graph_gradToHilbertVectorL2 (U := U) z hzH1
  have hz' : z ∈ closure (↑(h10GraphSubmodule U) :
      Set (ScalarL2 U × HilbertVectorL2 U)) := by
    change z ∈ (h10GraphSubmodule U).topologicalClosure at hz
    rw [← Submodule.topologicalClosure_coe]
    exact hz
  obtain ⟨ψ, hψ, hlim⟩ := mem_closure_iff_seq_limit.1 hz'
  choose φ hφ hφ' using hψ
  have hval : Tendsto (fun n => (φ n).toH1Function.toScalarL2) atTop (𝓝 v.toScalarL2) := by
    rw [show v.toScalarL2 = z.1 from hv]
    exact hlim.fst_nhds.congr (fun n => (hφ n).symm)
  have hgrad : Tendsto (fun n => (φ n).toH1Function.gradToHilbertVectorL2)
      atTop (𝓝 v.gradToHilbertVectorL2) := by
    rw [show v.gradToHilbertVectorL2 = z.2 from hv']
    exact hlim.snd_nhds.congr (fun n => (hφ' n).symm)
  have hcoord (i : Fin d) : Tendsto (fun n => (φ n).toH1Function.gradCoordToScalarL2 i)
      atTop (𝓝 (v.gradCoordToScalarL2 i)) := by
    rw [EMetric.tendsto_nhds] at hgrad ⊢
    intro ε hε
    exact (hgrad ε hε).mono fun n hn =>
      (cutoff_gradient_coord_edist_le (φ n).toH1Function v i).trans_lt hn
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ψn := fun n m => H10Function.approxH1 hU (φ n) m
  have hdiag (n : ℕ) : ∃ m : ℕ,
      dist (ψn n m).toScalarL2 (φ n).toH1Function.toScalarL2 < r n ∧
      ∀ i : Fin d, dist ((ψn n m).gradCoordToScalarL2 i) ((φ n).toH1Function.gradCoordToScalarL2 i) < r n := by
    have hrn : 0 < r n := by dsimp [r]; positivity
    have hvn := (Metric.tendsto_nhds.1 (H10Function.tendsto_approxH1_toScalarL2 hU (φ n))) _ hrn
    have hgn (i : Fin d) :=
      (Metric.tendsto_nhds.1 (H10Function.tendsto_approxH1_gradCoordToScalarL2 hU (φ n) i)) _ hrn
    exact (hvn.and (eventually_all.2 hgn)).exists
  choose N hN using hdiag
  have hclose {E : Type} [MetricSpace E] {f g : ℕ → E} {a : E}
      (hg : Tendsto g atTop (𝓝 a)) (h : ∀ n, dist (f n) (g n) ≤ r n) :
      Tendsto f atTop (𝓝 a) := by
    rw [tendsto_iff_dist_tendsto_zero] at hg ⊢
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => (dist_triangle (f n) (g n) a).trans (add_le_add (h n) le_rfl))
      (by simpa only [zero_add] using hr.add hg)
  have hs : Tendsto (fun n => (ψn n (N n)).toScalarL2) atTop (𝓝 v.toScalarL2) :=
    hclose (f := fun n => (ψn n (N n)).toScalarL2) hval (fun n => (hN n).1.le)
  have hics (i : Fin d) : Tendsto (fun n => (ψn n (N n)).gradCoordToScalarL2 i)
      atTop (𝓝 (v.gradCoordToScalarL2 i)) :=
    hclose (f := fun n => (ψn n (N n)).gradCoordToScalarL2 i) (hcoord i)
      (fun n => ((hN n).2 i).le)
  refine ⟨{ toH1Function := v
            approx := fun n => (φ n).approx (N n)
            approx_smooth := fun n => (φ n).approx_smooth (N n)
            approx_hasCompactSupport := fun n => (φ n).approx_hasCompactSupport (N n)
            approx_support_subset := fun n => (φ n).approx_support_subset (N n)
            tendsto_approx := ?_
            tendsto_approx_grad := ?_ }, hv, hv'⟩
  · have hh : Tendsto (fun n => edist (ψn n (N n)).toScalarL2 v.toScalarL2) atTop (𝓝 0) := by
      simpa only [id_eq, Function.comp_def, edist_self] using
        ((continuous_id.edist (continuous_const (y := v.toScalarL2))).continuousAt.tendsto.comp hs)
    exact hh.congr fun n => scalarL2_edist_eq (ψn n (N n)).memL2 v.memL2
  · intro i
    have hh : Tendsto (fun n => edist ((ψn n (N n)).gradCoordToScalarL2 i)
        (v.gradCoordToScalarL2 i)) atTop (𝓝 0) := by
      simpa only [id_eq, Function.comp_def, edist_self] using ((continuous_id.edist
        (continuous_const (y := v.gradCoordToScalarL2 i))).continuousAt.tendsto.comp (hics i))
    exact hh.congr fun n => scalarL2_edist_eq ((ψn n (N n)).grad_memL2 i) (v.grad_memL2 i)

private theorem bounded_h10_closed_range (hU : IsOpen U) (hB : IsBoundedDomain U) :
    IsClosed (Set.range (H10GraphClosed.gradientCLM (U := U))) := by
  obtain ⟨C, hC, hP⟩ := bounded_h10_poincare hU hB
  let D : NNReal := ⟨C + 1, by positivity⟩
  have H : AntilipschitzWith D (H10GraphClosed.gradientCLM (U := U)) := by
    apply (H10GraphClosed.gradientCLM (U := U)).antilipschitz_of_bound
    intro z
    have hz := h10GraphClosedSubmodule_norm_value_le_of_forall_h10 hP z.2
    change max ‖z.1.1‖ ‖z.1.2‖ ≤ (C + 1) * ‖z.1.2‖
    have h := mul_nonneg hC (norm_nonneg z.1.2)
    exact max_le (by linarith [norm_nonneg z.1.2]) (by linarith)
  exact H.isClosed_range (H10GraphClosed.gradientCLM (U := U)).uniformContinuous

/-- The closed potential zero-trace space consists of actual gradients on
bounded open domains. -/
theorem cutoff_zeroTraceClosureRealization (hU : IsOpen U) (hB : IsBoundedDomain U) :
    PotentialSolenoidalL2Data.HasPotentialZeroTraceClosureRealization U := by
  intro F hF
  let G := fun f : VectorL2 U => vectorL2ToHilbertVectorL2 (U := U) f
  let S := Set.range (H10GraphClosed.gradientCLM (U := U))
  have hclosed : IsClosed (G ⁻¹' S) :=
    (bounded_h10_closed_range hU hB).preimage (vectorL2ToHilbertVectorL2 (U := U)).continuous
  have hsub : (↑(potentialZeroTraceSubmodule U) : Set (VectorL2 U)) ⊆ G ⁻¹' S := by
    rintro f ⟨g, hg, he, u, hu⟩
    have hz : (u.toH1Function.toScalarL2, u.toH1Function.gradToHilbertVectorL2) ∈
        (h10GraphClosedSubmodule U).toSubmodule :=
      (Submodule.le_topologicalClosure _) (h10_pair_mem_h10GraphSubmodule u)
    refine ⟨⟨_, hz⟩, ?_⟩
    change u.toH1Function.gradToHilbertVectorL2 = vectorL2ToHilbertVectorL2 (U := U) f
    rw [← he, vectorL2ToHilbertVectorL2_toVectorL2]
    apply Lp.ext
    filter_upwards [u.toH1Function.coeFn_gradToHilbertVectorL2,
      coeFn_toHilbertVectorL2OfVecField (U := U) hg] with x hx hy
    rw [hx, hy, hu]
  have hl : F ∈ closure (↑(potentialZeroTraceSubmodule U) : Set (VectorL2 U)) := by
    change F ∈ (potentialZeroTraceSubmodule U).topologicalClosure at hF
    rw [← Submodule.topologicalClosure_coe]
    exact hF
  obtain ⟨z, hz⟩ := closure_minimal hsub hclosed hl
  obtain ⟨u, _, hu⟩ := bounded_h10_graph_realization hU z.2
  have he : u.toH1Function.gradToHilbertVectorL2 = vectorL2ToHilbertVectorL2 (U := U) F :=
    hu.trans hz
  have he' := congrArg (hilbertVectorL2ToVectorL2 (U := U)) he
  rw [hilbertVectorL2ToVectorL2_vectorL2ToHilbertVectorL2] at he'
  have hu' : u.toH1Function.gradToVectorL2 = F := by
    simpa only [H1Function.gradToVectorL2, H1Function.gradToHilbertVectorL2,
      hilbertVectorL2ToVectorL2_toHilbertVectorL2] using he'
  have hbase : IsPotentialZeroTraceOn U u.toH1Function.grad := ⟨u, rfl⟩
  apply hbase.congr_ae
  rw [← hu']
  exact u.toH1Function.coeFn_gradToVectorL2.symm

end SpontaneousStochasticity.CoarseObservables
