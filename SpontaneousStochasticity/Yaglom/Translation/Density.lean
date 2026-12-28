module

public import SpontaneousStochasticity.Statements.Defs.Yaglom.H1Pair
public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.Analysis.Distribution.TestFunction
import SpontaneousStochasticity.Yaglom.Translation.Cutoff
import SpontaneousStochasticity.Yaglom.Translation.MollifiedH1
import SpontaneousStochasticity.Energyform.WeakOperators
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Convolution

/-! Compact smooth tests are dense in the whole-space weak H¹ graph. -/

public section

namespace SpontaneousStochasticity.Yaglom

open Filter Homogenization MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ}

private noncomputable def pack (u : H1Function (univ : Set (Vec d))) : H1Pair d :=
  (u.toScalarL2, Energyform.wholeGradientIso u.gradToHilbertVectorL2)

private theorem pack_value_ae (u : H1Function (univ : Set (Vec d))) : ⇑(pack u).1 =ᵐ[volume] ⇑u := by
  simpa only [pack, volumeMeasureOn, Measure.restrict_univ] using u.coeFn_toScalarL2

private theorem pack_grad_ae (u : H1Function (univ : Set (Vec d))) :
    ⇑(pack u).2 =ᵐ[volume] fun x => (WithLp.toLp 2 (u.grad x) : EVec d) := by
  have he := Energyform.wholeGradientIso_ae u.gradToHilbertVectorL2
  refine he.trans ?_
  have h : ∀ᵐ x ∂(volume : Measure (Vec d)), u.gradToHilbertVectorL2 x = hilbertifyVecField u.grad x := by
    simpa only [volumeMeasureOn, Measure.restrict_univ, Filter.EventuallyEq] using
      u.coeFn_gradToHilbertVectorL2
  exact h.mono fun _ hx => hx

private theorem vector_eLpNorm_le_coord_sum (f : Vec d → Vec d)
    (hf : ∀ i, AEStronglyMeasurable (fun x => f x i) volume) :
    eLpNorm (fun x => (WithLp.toLp 2 (f x) : EVec d)) 2 volume ≤
      ∑ i, eLpNorm (fun x => f x i) 2 volume := by
  let F (i : Fin d) (x : Vec d) : EVec d := PiLp.single 2 i (f x i)
  have he (x : Vec d) : (WithLp.toLp 2 (f x) : EVec d) = ∑ i, F i x := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_sum]
    funext j
    simp [F, Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]
  have hnorm (i : Fin d) : eLpNorm (F i) 2 volume = eLpNorm (fun x => f x i) 2 volume := by
    have hi : Isometry (fun t : ℝ => (PiLp.single 2 i t : EVec d)) := by
      apply Isometry.of_dist_eq
      intro a b
      rw [dist_eq_norm, dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single]
    have hc := hi.continuous
    exact eLpNorm_congr_norm_ae (hc.comp_aestronglyMeasurable (hf i)) (hf i)
      (.of_forall fun x => PiLp.norm_single 2 (fun _ : Fin d => ℝ) i (f x i))
  have hs : (fun x => (WithLp.toLp 2 (f x) : EVec d)) = ∑ i, F i := by
    funext x
    rw [Finset.sum_apply, he]
  rw [hs, ← Finset.sum_congr rfl (fun i _ => hnorm i)]
  exact eLpNorm_sum_le (by norm_num)

private theorem tendsto_pack {v : ℕ → H1Function (univ : Set (Vec d))} {u : H1Function (univ : Set (Vec d))}
    (hv : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 volume) atTop (𝓝 0))
    (hg : ∀ i, Tendsto (fun n => eLpNorm (fun x => (v n).grad x i - u.grad x i) 2 volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => pack (v n)) atTop (𝓝 (pack u)) := by
  apply Tendsto.prodMk_nhds
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    convert hv using 1
    funext n
    simp only [Measure.restrict_univ]
    apply eLpNorm_congr_ae
    filter_upwards [pack_value_ae (v n), pack_value_ae u] with x h₁ h₂
    exact congrArg₂ Sub.sub h₁ h₂
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    have hsum : Tendsto (fun n => ∑ i, eLpNorm
        (fun x => (v n).grad x i - u.grad x i) 2 volume) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hg i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hsum (fun _ => bot_le) fun n => ?_
    have he : (⇑(pack (v n)).2 - ⇑(pack u).2) =ᵐ[volume]
        fun x => (WithLp.toLp 2 (fun i => (v n).grad x i - u.grad x i) : EVec d) := by
      filter_upwards [pack_grad_ae (v n), pack_grad_ae u] with x h₁ h₂
      change ((pack (v n)).2 x - (pack u).2 x : EVec d) = _
      rw [h₁, h₂]
      rfl
    change eLpNorm (⇑(pack (v n)).2 - ⇑(pack u).2) 2 volume ≤ _
    rw [eLpNorm_congr_ae he]
    apply vector_eLpNorm_le_coord_sum
    intro i
    have mem (q : H1Function (univ : Set (Vec d))) : MemLp (fun x => q.grad x i) 2 volume := by
      simpa only [MemL2On, Measure.restrict_univ] using q.gradMemL2 i
    exact ((mem (v n)).sub (mem u)).aestronglyMeasurable

private def smoothGraph (d : ℕ) : Set (H1Pair d) :=
  {v | ∃ φ : 𝓓((⊤ : Opens (Vec d)), ℝ), (⇑v.1) =ᵐ[volume] ⇑φ ∧
    (fun x => WithLp.ofLp (v.2 x)) =ᵐ[volume] fun x i => fderiv ℝ (⇑φ) x (basisVec i)}

private theorem pack_compact_mem_closure (u : H1Function (univ : Set (Vec d))) (hu : HasCompactSupport (⇑u)) :
    pack u ∈ closure (smoothGraph d) := by
  have hloc : LocallyIntegrable (⇑u) volume := by
    simpa only [MemL2On, Measure.restrict_univ] using u.memL2.locallyIntegrable (by norm_num)
  let f (n : ℕ) := yaglomMollify n (⇑u)
  have hs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n) := contDiff_yaglomMollify n hloc
  have hc (n : ℕ) : HasCompactSupport (f n) := hasCompactSupport_yaglomMollify n hu
  let v (n : ℕ) : H1Function (univ : Set (Vec d)) := H1Function.ofContDiff isOpen_univ ((hs n).of_le (by simp)) (hc n)
  have hval (n : ℕ) : (⇑(v n)) = f n := rfl
  have hgrad (n : ℕ) (i : Fin d) (x : Vec d) :
      (v n).grad x i = yaglomMollify n (fun x => u.grad x i) x :=
    fderiv_yaglomMollify_apply n hloc (u.hasWeakGradient i) x
  have hconv {m : Measure (Vec d)} (hm : m = volume) {g : Vec d → ℝ} (hg : MemLp g 2 m) :
      Tendsto (fun n => eLpNorm (fun x => yaglomMollify n g x - g x) 2 volume) atTop (𝓝 0) := by
    obtain ⟨S, hS, hrepr⟩ := exists_yaglomMollifyLp hm (hg.toLp g)
    have hrep : ⇑(hg.toLp g) =ᵐ[volume] g := by simpa only [← hm] using hg.coeFn_toLp
    have hsm (n : ℕ) : (⇑(S n)) =ᵐ[volume] yaglomMollify n g := by
      have hconv' : yaglomMollify n (⇑(hg.toLp g)) = yaglomMollify n g :=
        convolution_congr _ hrep EventuallyEq.rfl
      exact (hrepr n).trans (EventuallyEq.of_eq hconv')
    have he (n : ℕ) : eLpNorm (⇑(S n) - ⇑(hg.toLp g)) 2 m =
        eLpNorm (fun x => yaglomMollify n g x - g x) 2 volume := by
      simp only [hm]
      exact eLpNorm_congr_ae ((hsm n).sub hrep)
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hS
    simpa only [he] using h
  have hl := tendsto_pack (v := v) (u := u)
    (by simpa only [hval] using hconv Measure.restrict_univ u.memL2)
    (fun i => by simpa only [hgrad] using hconv Measure.restrict_univ (u.gradMemL2 i))
  apply mem_closure_of_tendsto hl
  refine .of_forall fun n => ?_
  let φ : 𝓓((⊤ : Opens (Vec d)), ℝ) := ⟨f n, hs n, hc n, subset_univ _⟩
  refine ⟨φ, pack_value_ae (v n), ?_⟩
  exact (pack_grad_ae (v n)).mono fun x hx => congrArg WithLp.ofLp hx

/-- Smooth compact tests approximate both the value and the weak gradient in real L². -/
theorem exists_smooth_h1Pair_tendsto {d : ℕ} (w : H1Pair d)
    (hw : HasWeakGradientOn Set.univ (⇑w.1) (fun x => WithLp.ofLp (w.2 x))) :
    ∃ (phi : ℕ → 𝓓((⊤ : Opens (Vec d)), ℝ)) (v : ℕ → H1Pair d),
      Tendsto v atTop (𝓝 w) ∧
      ∀ n, ((⇑(v n).1) =ᵐ[volume] (⇑(phi n))) ∧
        (fun x => WithLp.ofLp ((v n).2 x)) =ᵐ[volume]
          fun x i => fderiv ℝ (⇑(phi n)) x (basisVec i) := by
  let u : H1Function (univ : Set (Vec d)) :=
    { toFun := w.1
      grad := fun x => WithLp.ofLp (w.2 x)
      memL2 := Lp.memLp w.1
      gradMemL2 := fun i => (EuclideanSpace.proj i : EVec d →L[ℝ] ℝ).comp_memLp'
        ((Lp.memLp w.2).restrict univ)
      hasWeakGradient := hw }
  have hu : pack u = w := by
    apply Prod.ext
    · apply Lp.ext
      simpa only [Measure.restrict_univ] using pack_value_ae u
    · exact Lp.ext (pack_grad_ae u)
  obtain ⟨v, hcomp, hv, hg⟩ := exists_yaglom_cutoff_h1 u
  have hcl : w ∈ closure (smoothGraph d) := by
    rw [← hu]
    exact isClosed_closure.mem_of_tendsto (tendsto_pack hv hg)
      (.of_forall fun n => pack_compact_mem_closure (v n) (hcomp n))
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose φ hval hgrad using hseq
  exact ⟨φ, seq, hlim, fun n => ⟨hval n, hgrad n⟩⟩

end SpontaneousStochasticity.Yaglom
