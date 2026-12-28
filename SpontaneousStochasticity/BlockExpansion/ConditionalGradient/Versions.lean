module

public import SpontaneousStochasticity.BlockExpansion.ConditionalGradient.Bounds
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Perturb.HolderCalculus
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # Representatives of conditional potentials and their local norms -/

@[expose] public section
noncomputable section

namespace SpontaneousStochasticity.BlockExpansion.ConditionalGradient

open MeasureTheory Homogenization Grad Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {hP : ShellLaw d γ cstar P}

open Pairing Perturb Algsuperdiff.Section4.Support

variable {V S : Set (Vec d)} {E : Type*} [NormedAddCommGroup E] {α : ℝ}

lemma extend (hα : 0 ≤ α) {f : Vec d → E} (hf : ContinuousOn f (closure S)) :
    pairingHolderSeminormOn (closure S) α f ≤ pairingHolderSeminormOn S α f := by
  by_cases hs : pairingHolderSeminormOn S α f = ∞
  · rw [hs]; exact le_top
  let C := (pairingHolderSeminormOn S α f).toReal
  have hd : Continuous (fun p : Vec d × Vec d => euclideanDist p.1 p.2) := by
    unfold euclideanDist euclideanNorm vecNormSq vecDot
    fun_prop
  have hb : ∀ p ∈ S ×ˢ S, ‖f p.1 - f p.2‖ ≤ C * euclideanDist p.1 p.2 ^ α :=
    fun _ hp => perturb_pair_norm_le (lt_top_iff_ne_top.mpr hs) hp.1 hp.2
  have hc : ContinuousOn (fun p : Vec d × Vec d => ‖f p.1 - f p.2‖) (closure (S ×ˢ S)) := by
    rw [closure_prod_eq]
    exact ((hf.comp continuous_fst.continuousOn (fun _ h => h.1)).sub
      (hf.comp continuous_snd.continuousOn (fun _ h => h.2))).norm
  refine (perturb_holder_le_of_pairs (C := C) ?_).trans (ENNReal.ofReal_toReal_le)
  intro x hx y hy
  exact le_on_closure hb hc (continuousOn_const.mul
    (hd.continuousOn.rpow_const (fun _ _ => Or.inr hα))) (x := (x,y))
    (by rw [closure_prod_eq]; exact ⟨hx,hy⟩)

lemma holder_eq {f g : Vec d → E} (h : Set.EqOn f g V) (α : ℝ) :
    pairingHolderSeminormOn V α f = pairingHolderSeminormOn V α g := by
  unfold pairingHolderSeminormOn
  refine iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y => iSup_congr fun hy => ?_
  rw [h hx, h hy]

/-- The Hölder seminorm of a continuous representative is measurable up to a
null set, by restriction to a countable dense subset. -/
lemma holder_meas (hα : 0 ≤ α) {f : ShellSequence d → Vec d → E}
    (hm : ∀ x, StronglyMeasurable (fun ω => f ω x))
    (hc : ∀ᵐ ω ∂P.toMeasure, ContinuousOn (f ω) (closure V)) :
    AEMeasurable (fun ω => pairingHolderSeminormOn V α (f ω)) P.toMeasure := by
  obtain ⟨S,hS,hs,ht⟩ := TopologicalSpace.exists_countable_dense_subset V
  have hm' : Measurable (fun ω => pairingHolderSeminormOn S α (f ω)) := by
    refine Measurable.biSup S hS fun x _ => Measurable.biSup S hS fun y _ => Measurable.iSup fun _ => ?_
    exact (((hm x).sub (hm y)).norm.measurable.div_const _).ennreal_ofReal
  apply hm'.aemeasurable.congr
  filter_upwards [hc] with ω hw
  exact le_antisymm (perturb_holder_mono hs)
    ((perturb_holder_mono ht).trans (extend hα (hw.mono (closure_mono hs))))

lemma ae_eqOn {f g : ShellSequence d → Vec d → E}
    (hf : ∀ᵐ ω ∂P.toMeasure, ContinuousOn (f ω) (closure V))
    (hg : ∀ᵐ ω ∂P.toMeasure, ContinuousOn (g ω) (closure V))
    (he : ∀ x ∈ closure V, (fun ω => f ω x) =ᵐ[P.toMeasure] fun ω => g ω x) :
    ∀ᵐ ω ∂P.toMeasure, Set.EqOn (f ω) (g ω) V := by
  obtain ⟨S,hS,hs,ht⟩ := TopologicalSpace.exists_countable_dense_subset V
  filter_upwards [hf,hg,(ae_ball_iff hS).mpr fun x hx => he x (subset_closure (hs hx))]
    with ω hu hv h
  have hi := closure_mono hs
  intro x hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_on_closure (s := S) (f := fun y => ‖f ω y - g ω y‖) (g := fun _ => (0 : ℝ))
      (fun y hy => by rw [h y hy, sub_self, norm_zero]) ((hu.mono hi).sub (hv.mono hi)).norm
      continuousOn_const (ht hx)))

lemma open_cube (x : Vec d) (m : ℤ) : IsOpen (cube x m) := by
  rw [cube, Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.isOpen_ball

lemma nested (m : ℤ) {i j : ℤ} (h : i ≤ j) :
    cube (0 : Vec d) (m+i) ⊆ cube 0 (m+j) := by
  rw [cube, cube, Classical.openCube_eq_supBall _ (by positivity),
    Classical.openCube_eq_supBall _ (by positivity)]
  apply Metric.ball_subset_ball
  gcongr
  norm_num

lemma inner (m : ℤ) {i j : ℤ} (h : i < j) :
    closure (cube (0 : Vec d) (m+i)) ⊆ cube 0 (m+j) := by
  rw [cube, cube, Classical.closure_openCube_eq_supClosedBall _ (by positivity),
    Classical.openCube_eq_supBall _ (by positivity)]
  apply Metric.closedBall_subset_ball
  gcongr
  norm_num

lemma restrict_solution {a : CoeffField d} {f : Vec d → ℝ} {g F : Vec d → Vec d}
    (h : Solves a V f g F) (ho : IsOpen S) (hs : S ⊆ V) : Solves a S f g F := by
  obtain ⟨u,hf,hg,hu⟩ := h
  exact ⟨u.restrict ho hs, ae_restrict_of_ae_restrict_of_subset hs hf,
    ae_restrict_of_ae_restrict_of_subset hs hg,
    Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict ho hs hu⟩

lemma exact_solution {a : CoeffField d} {f : Vec d → ℝ} {g F : Vec d → Vec d}
    (h : Solves a V f g F) :
    ∃ u : H1Function V, u.toFun = f ∧ u.grad = g ∧ IsDivFormWeakSolutionOn a V u F := by
  obtain ⟨u,hf,hg,hu⟩ := h
  have hw : HasWeakGradientOn V f g := by
    intro i φ hφ hk ht
    refine Eq.trans ?_ ((u.hasWeakGradient i φ hφ hk ht).trans ?_)
    · exact integral_congr_ae (hf.symm.mul (Filter.EventuallyEq.rfl))
    · exact congrArg Neg.neg (integral_congr_ae ((hg.fun_comp (fun v => v i)).mul
        Filter.EventuallyEq.rfl))
  refine ⟨⟨f,g,u.memL2.ae_eq hf, fun i => (u.gradMemL2 i).ae_eq
    (hg.fun_comp (fun v => v i)), hw⟩, rfl, rfl, ?_⟩
  intro φ
  refine Eq.trans ?_ (hu φ)
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx]

variable (b : Expansion hP) {w v : ShellSequence d → Vec d → ℝ}
  {g l F L : ShellSequence d → Vec d → Vec d}

/-- Two versions of a conditional pair agree simultaneously in value and load
on the large cube, and their gradients agree almost everywhere in space. -/
lemma transfer (hw : b.MeanPair w g F) (hv : b.MeanPair v l L) :
    ∀ᵐ ω ∂P.toMeasure, Set.EqOn (v ω) (w ω) (b.Q 5) ∧ Set.EqOn (L ω) (F ω) (b.Q 5) ∧
      l ω =ᵐ[volume] g ω := by
  obtain ⟨_,_,hc,he,G,hG,rfl⟩ := hw
  obtain ⟨_,_,hd,hf,J,hJ,rfl⟩ := hv
  have hw' := ae_eqOn (hd.mono fun _ h => h.1) (hc.mono fun _ h => h.1)
    (fun x hx => (hf x hx).2.2.1.trans (he x hx).2.2.1.symm)
  have hF := ae_eqOn (hd.mono fun _ h => h.2) (hc.mono fun _ h => h.2)
    (fun x hx => (hf x hx).2.2.2.trans (he x hx).2.2.2.symm)
  filter_upwards [hw',hF,ae_ae_shellRealization_congr hP (hJ.trans hG.symm)] with ω a c e
  exact ⟨a,c,e.fun_comp HilbertVec.toVec⟩

lemma transferred_solution (hw : b.MeanPair w g F) (hv : b.MeanPair v l L)
    (hs : ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (v ω) (l ω) (L ω)) :
    ∀ᵐ ω ∂P.toMeasure, Solves (b.a ω) (b.Q 5) (w ω) (g ω) (F ω) := by
  filter_upwards [transfer b hw hv, hs] with ω he h
  obtain ⟨u,hu,hg,hs⟩ := h
  have hm := (open_cube (0 : Vec d) (b.m + 5)).measurableSet
  have hz : (volume.restrict (b.Q 5)) (b.Q 5)ᶜ = 0 := by
    rw [Measure.restrict_apply hm.compl, Set.compl_inter_self, measure_empty]
  refine ⟨u,hu.trans (he.1.aeEq hz), hg.trans (ae_restrict_of_ae he.2.2), fun φ => ?_⟩
  rw [hs φ]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [he.2.1.aeEq hz] with x hx
  rw [hx]

lemma transferred_sizes (hw : b.MeanPair w g F) (hv : b.MeanPair v l L) (β : ℝ) :
    b.Y β 3 v l 0 =ᵐ[P.toMeasure] b.Y β 3 w g 0 ∧
    (fun ω => loadSize b.m β b.s (b.Q 3) (L ω)) =ᵐ[P.toMeasure]
      fun ω => loadSize b.m β b.s (b.Q 3) (F ω) := by
  have hs : b.Q 3 ⊆ b.Q 5 := nested _ (by norm_num)
  constructor
  · filter_upwards [transfer b hw hv] with ω he
    have hg : HilbertVec.ofVec ∘ l ω =ᵐ[(volume (b.Q 3))⁻¹ • volume.restrict (b.Q 3)]
        HilbertVec.ofVec ∘ g ω :=
      Measure.smul_absolutelyContinuous.ae_eq (ae_restrict_of_ae (he.2.2.fun_comp HilbertVec.ofVec))
    unfold Expansion.Y localSize energy spatialL2 holderPairNorm
    rw [eLpNorm_congr_ae hg, holder_eq (he.1.mono hs)]
  · filter_upwards [transfer b hw hv] with ω he
    unfold loadSize
    rw [holder_eq (Set.EqOn.comp_left (g := HilbertVec.ofVec) (he.2.1.mono hs))]

lemma local_meas {β : ℝ} (hb : β ≤ 1) (hw : b.MeanPair w g F) :
    AEStronglyMeasurable (b.Y β 1 w g F) P.toMeasure := by
  obtain ⟨hm,hn,hc,_,G,_,rfl⟩ := hw
  have hs : closure (b.Q 1) ⊆ closure (b.Q 5) := closure_mono (nested _ (by norm_num))
  have hu := holder_meas (sub_nonneg.mpr hb) (f := w)
    (fun x => (hm.comp (measurable_id.prodMk (measurable_const (a := x)))).stronglyMeasurable)
    (hc.mono fun _ h => h.1.mono hs)
  have ht := (HilbertVec.continuousLinearEquivVec d).symm.continuous
  have hl := holder_meas (sub_nonneg.mpr hb) (V := b.Q 1) (f := fun ω => HilbertVec.ofVec ∘ F ω)
    (fun x => (ht.measurable.comp
      (hn.comp (measurable_id.prodMk (measurable_const (a := x))))).stronglyMeasurable)
    (hc.mono fun _ h => ht.comp_continuousOn (h.2.mono hs))
  have := prob (0 : Vec d) (b.m+1)
  have hg := spatial_meas (measurable_shellRealization (Lp.stronglyMeasurable G).measurable) (b.Q 1)
  exact ((aemeasurable_const.mul hg.aemeasurable).add
    ((aemeasurable_const.mul hu).add (aemeasurable_const.mul hl))).aestronglyMeasurable

end SpontaneousStochasticity.BlockExpansion.ConditionalGradient
