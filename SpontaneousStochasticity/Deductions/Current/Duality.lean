module

public import SpontaneousStochasticity.Deductions.Current.Weak
import SpontaneousStochasticity.Fractional.FrozenDuality
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.CurrentResults.Support.Pairing
import Mathlib.Analysis.InnerProductSpace.Dual
import SpontaneousStochasticity.Domain.ZeroExtension
import SpontaneousStochasticity.Endpoint.DerivativeBesselMap
import SpontaneousStochasticity.Endpoint.FrozenMultiplier

/-! # Testing weak gradients of Dirichlet potentials by Hölder fields -/

public section

namespace SpontaneousStochasticity.Deductions.Current

open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support CurrentOperatorLimit CurrentResults Filter Homogenization
open MeasureTheory TopologicalSpace TemperedDistribution
open scoped ENNReal SchwartzMap Topology ComplexInnerProductSpace

variable {d : ℕ} {Q : Opens (Vec d)}

/-- A smooth cutoff equal to one on the cube belongs to every Sobolev space. -/
theorem cutoff (hb : Bornology.IsBounded (Q : Set (Vec d))) (q : ℝ) :
    ∃ (χ : Vec d → ℝ) (D : ℝ), ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x ∈ (Q : Set (Vec d)), χ x = 1) ∧ 0 ≤ D ∧ HasSobolevNormLE q χ D := by
  obtain ⟨r, hr⟩ := hb.subset_ball (0 : Vec d)
  let R := max r 1
  let χ : ContDiffBump (0 : Vec d) :=
    ⟨R, R + 1, zero_lt_one.trans_le (le_max_right ..), lt_add_one _⟩
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let f := ((χ.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left
    (map_zero Complex.ofRealCLM)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp e.contDiff))
  obtain ⟨v, hv⟩ := f.memSobolev (s := q) (p := 2)
  refine ⟨χ, ‖v‖, χ.contDiff, χ.hasCompactSupport, fun x hx => ?_, norm_nonneg _,
    f.toLp 2 volume, v, ?_, ?_, le_rfl⟩
  · exact (χ.eventuallyEq_one_of_mem_ball
      (Metric.ball_subset_ball (le_max_left ..) (hr hx))).eq_of_nhds
  · exact f.coeFn_toLp 2 volume
  · rwa [Lp.toTemperedDistribution_toLp_eq]

/-- Differentiation of a zero extension loses one Sobolev order. The zero
trace removes the boundary term, including for tests crossing the faces. -/
theorem gradient_bound (hb : Bornology.IsBounded (Q : Set (Vec d))) (q C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : DirichletTrial Q, HasSobolevNormLE (1 - q) (extendedPotential t) C →
      ∀ i, HasSobolevNormLE (-q)
        ((Q : Set (Vec d)).indicator (fun x => t.1.toH1Function.grad x i)) B := by
  have hQ := Q.isOpen.measurableSet
  choose T hT using fun i : Fin d =>
    Endpoint.exists_bessel_derivative_clm (1 - q) (EuclideanSpace.basisFun (Fin d) ℝ i)
  refine ⟨∑ j, ‖T j‖ * |C|, by positivity, ?_⟩
  rintro t ⟨U, V, hU, hV, hC⟩ i
  have he : U = oplimitZeroExtendL2 hQ (potential t) :=
    Lp.ext (EventuallyEq.trans hU (EventuallyEq.symm (oplimitZeroExtendL2_ae hQ _)))
  rw [he] at hV
  let g := (Q : Set (Vec d)).indicator (fun x => t.1.toH1Function.grad x i)
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hQ).2 (t.1.toH1Function.grad_memL2 i)
  have hgc : MemLp (fun x : EuclideanSpace ℝ (Fin d) => Complex.ofReal (g (WithLp.ofLp x)))
      2 volume := (hg.comp_measurePreserving (PiLp.volume_preserving_ofLp _)).ofReal
  have hd := Domain.domain_dirichlet_fourier_derivative hQ hb t.1 i (hgc.toLp _) hgc.coeFn_toLp
  have h := hT i V _ hV
  unfold potential at h
  rw [show 1 - q - 1 = -q by ring, hd] at h
  refine ⟨_, T i V, hgc.coeFn_toLp, h, ?_⟩
  exact ((T i).le_opNorm V).trans ((mul_le_mul_of_nonneg_left
    (hC.trans (le_abs_self _)) (norm_nonneg _)).trans
      (Finset.single_le_sum (f := fun j => ‖T j‖ * |C|)
        (fun j _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)))

/-- The order-q multiplier estimate bounds the gradient pairing by the
uniform and Hölder bounds of the test field, whenever q is below its exponent. -/
theorem test_bound (hb : Bornology.IsBounded (Q : Set (Vec d)))
    {q β : ℝ} (hq : 0 < q) (hβ : q < β) (hβ' : β ≤ 1) (C : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : DirichletTrial Q, HasSobolevNormLE (1 - q) (extendedPotential t) C →
      ∀ (G : Vec d → Vec d) (M : ℝ), 0 ≤ M → Continuous G → (∀ x, ‖G x‖ ≤ M) →
      HolderSeminormBoundOn Set.univ β M G →
        |∫ x in (Q : Set (Vec d)), vecDot (t.1.toH1Function.grad x) (G x)| ≤ A * M := by
  obtain ⟨B, hB, hgrad⟩ := gradient_bound hb q C
  obtain ⟨χ, D, _, _, hχ, hD, hχq⟩ := cutoff hb q
  obtain ⟨L, hL, hmul⟩ := Endpoint.exists_hasSobolevNormLE_multiplier (d := d) hq hβ hβ'
  refine ⟨∑ _ : Fin d, L * D * B, by positivity, ?_⟩
  intro t ht G M hM hG hs hh
  let U := (Q : Set (Vec d))
  let v := t.1.toH1Function
  have hQ := Q.isOpen.measurableSet
  have hi (i : Fin d) : MemLp (fun x => G x i) 2 (volume.restrict U) := by
    let : IsFiniteMeasure (volume.restrict U) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hb.measure_lt_top⟩
    exact MemLp.of_bound ((continuous_apply i).comp hG).aestronglyMeasurable M
      (ae_of_all _ fun x => (norm_le_pi_norm (G x) i).trans (hs x))
  change |∫ x in U, ∑ i, v.grad x i * G x i| ≤ _
  rw [integral_finsetSum Finset.univ (f := fun i x => v.grad x i * G x i) (fun i _ => (v.gradMemL2 i).integrable_mul (hi i)), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hosc (x y : EuclideanSpace ℝ (Fin d)) :
      ‖G (WithLp.ofLp y) i - G (WithLp.ofLp x) i‖ ≤ M * ‖y - x‖ ^ β := by
    refine (norm_le_pi_norm (G (WithLp.ofLp y) - G (WithLp.ofLp x)) i).trans
      ((hh _ (Set.mem_univ _) _ (Set.mem_univ _)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) ?_ (hq.trans hβ).le) hM))
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg (y - x))).2 fun j => PiLp.norm_apply_le (y - x) j
  have hm := (hmul (fun x => G x i) M hM ((continuous_apply i).comp hG)
    (fun x => (norm_le_pi_norm (G x) i).trans (hs x)) hosc χ D).1 hχq
  have h := Support.pairing_sq_le_sobolev (hgrad t ht i) hm
  have he : (fun x => U.indicator (fun y => v.grad y i) x * (G x i * χ x)) =
      U.indicator (fun x => v.grad x i * G x i) := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hχ x hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  rw [he, integral_indicator hQ, ← mul_pow] at h
  rw [show L * D * B * M = L * M * D * B by ring]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "T" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2

/-- Pair the derivative with one H^q component by a bounded functional
of the order 1 − q Bessel potential. -/
private theorem derivative_functional (hb : Bornology.IsBounded (Q : Set (Vec d)))
    (q : ℝ) (i : Fin d) {f : Vec d → ℝ} {D : ℝ} (hf : HasSobolevNormLE q f D) :
    ∃ F : H →L[ℝ] ℝ, ∀ (t : DirichletTrial Q) (v : H),
      besselPotential E ℂ (1 - q) (T (oplimitZeroExtendL2 Q.isOpen.measurableSet (potential t))) = T v →
      F v = ∫ x in (Q : Set (Vec d)), t.1.toH1Function.grad x i * f x := by
  obtain ⟨w, z, hw, hz, _⟩ := hf
  obtain ⟨A, hA⟩ := Endpoint.exists_bessel_derivative_clm (1 - q)
    (EuclideanSpace.basisFun (Fin d) ℝ i)
  refine ⟨Complex.reCLM.comp (((innerSL ℂ z).comp A).restrictScalars ℝ), ?_⟩
  intro t v hv
  let hQ := Q.isOpen.measurableSet
  let g := (Q : Set (Vec d)).indicator (fun x => t.1.toH1Function.grad x i)
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hQ).2 (t.1.toH1Function.grad_memL2 i)
  have hgc : MemLp (fun x : E => Complex.ofReal (g (WithLp.ofLp x))) 2 volume :=
    (hg.comp_measurePreserving (PiLp.volume_preserving_ofLp _)).ofReal
  let a := hgc.toLp _
  have hd := Domain.domain_dirichlet_fourier_derivative hQ hb t.1 i a hgc.coeFn_toLp
  have ha := hA v _ hv
  unfold potential at ha
  rw [show 1 - q - 1 = -q by ring] at ha
  have ha' : besselPotential E ℂ (-q) (Lp.toTemperedDistribution a) = T (A v) :=
    (congrArg (besselPotential E ℂ (-q)) hd.symm).trans ha
  let e := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have hm : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  have he : inner ℂ a w = Complex.ofReal (∫ x, g x * f x) := by
    rw [L2.inner_def, ← integral_complex_ofReal, ← hm.integral_comp' (fun x => Complex.ofReal (g x * f x))]
    apply integral_congr_ae
    filter_upwards [hgc.coeFn_toLp, hw] with x hx hy
    rw [hx, hy, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
    rfl
  change (inner ℂ z (A v)).re = _
  rw [← Complex.conj_re, inner_conj_symm,
    ← Fractional.inner_eq_inner_opposite_besselPotential q a w (A v) z ha' hz, he,
    Complex.ofReal_re]
  rw [← integral_indicator hQ]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ (Q : Set (Vec d))
    · simp [g, hx]
    · simp [g, hx]

/-- Proposition 2.15(i). Weak Hˢ convergence passes the gradient pairing
against a fixed Hölder field in H^(1−s) after cutting off outside the cube. -/
theorem weak_gradient_pairing (hb : Bornology.IsBounded (Q : Set (Vec d)))
    {q β : ℝ} (hq : 0 < q) (hβ : q < β) (hβ' : β ≤ 1)
    {G : Vec d → Vec d} (hG : Continuous G) (hc : HasCompactSupport G)
    {K : ℝ} (hK : 0 ≤ K) (hh : HolderSeminormBoundOn Set.univ β K G)
    {t : ℕ → DirichletTrial Q} {u : ScalarL2 (Q : Set (Vec d))} {C : ℝ}
    (hw : ∀ f, Tendsto (fun n => inner ℝ f (potential (t n))) atTop (𝓝 (inner ℝ f u)))
    (hs : ∀ᶠ n in atTop, HasSobolevNormLE (1 - q) (extendedPotential (t n)) C) :
    ∃ c : ℝ, Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
      vecDot ((t n).1.toH1Function.grad x) (G x)) atTop (𝓝 c) := by
  obtain ⟨V, z, _, hz, hweak⟩ := weak_sobolev hw hs
  obtain ⟨χ, D, _, _, hχ, _, hχq⟩ := cutoff hb q
  obtain ⟨L, _, hmul⟩ := Endpoint.exists_hasSobolevNormLE_multiplier (d := d) hq hβ hβ'
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hG
  let A := max K M
  have hA := hK.trans (le_max_left K M)
  have hcomp (i : Fin d) : ∃ c : ℝ, Tendsto (fun n => ∫ x in (Q : Set (Vec d)),
      (t n).1.toH1Function.grad x i * G x i) atTop (𝓝 c) := by
    have hosc (x y : E) :
        ‖G (WithLp.ofLp y) i - G (WithLp.ofLp x) i‖ ≤ A * ‖y - x‖ ^ β := by
      refine (norm_le_pi_norm (G (WithLp.ofLp y) - G (WithLp.ofLp x)) i).trans
        ((hh _ (Set.mem_univ _) _ (Set.mem_univ _)).trans (mul_le_mul (le_max_left K M)
          (Real.rpow_le_rpow (norm_nonneg _) ?_ (hq.trans hβ).le) (by positivity) hA))
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg (y - x))).2 fun j => PiLp.norm_apply_le (y - x) j
    have hm := (hmul (fun x => G x i) A hA ((continuous_apply i).comp hG)
      (fun x => (norm_le_pi_norm (G x) i).trans ((hM x).trans (le_max_right ..))) hosc χ D).1 hχq
    obtain ⟨F, hF⟩ := derivative_functional hb q i hm
    refine ⟨F V, (hweak F).congr' ?_⟩
    filter_upwards [hz] with n hn
    rw [hF (t n) _ hn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    rw [hχ x hx, mul_one]
  choose c h using hcomp
  refine ⟨∑ i, c i, (tendsto_finsetSum Finset.univ fun i _ => h i).congr fun n => ?_⟩
  symm
  apply integral_finsetSum
  intro i _
  have hi : MemLp (fun x => G x i) 2 (volume.restrict (Q : Set (Vec d))) :=
    (((continuous_apply i).comp hG).memLp_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := fun z : Vec d => z i) hc rfl)).restrict _
  exact ((t n).1.toH1Function.grad_memL2 i).integrable_mul hi

end SpontaneousStochasticity.Deductions.Current
