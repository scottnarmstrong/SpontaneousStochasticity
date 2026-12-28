module

public import SpontaneousStochasticity.Shell.Restrictions
import Algsuperdiff.Section3.Cutoff.LowerShellRange
import Algsuperdiff.Assumptions.ShellField.TranslationAction
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Section3.Provider.BadEvents.SupMeasurability
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Finite-range independence of lower-shell restrictions

Open windows are handled by ABK's integral-local independence. For general
windows, expand both about the origin, leaving room for open neighborhoods,
and then take the pointwise limit on every finite evaluation cylinder.
-/

public section

namespace SpontaneousStochasticity.Shell

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization Homogenization.Book.Ch02 MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix.Norms.Elementwise BoundedContinuousFunction

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Two open windows at the cutoff separation have independent restrictions. -/
theorem indep_lowerSigma_of_isOpen (hP : ShellLaw d gamma cstar P) (r : ℤ)
    {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    (hsep : ∀ ⦃x y⦄, x ∈ U → y ∈ V → Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y)) :
    Indep (lowerSigma r U) (lowerSigma r V) P.toMeasure := by
  obtain ⟨h, j1, j2, j3, j4, _⟩ := hP
  let M : ABKModel d := ⟨1, zero_lt_one, gamma, P, h, j1, j2, j3, j4⟩
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left
      (Cutoff.indep_lowerShellLocalSigma_of_cutoff_separation M r hU.measurableSet
        hV.measurableSet hsep)
      (lowerSigma_le_lowerShellLocalSigma r hU))
    (lowerSigma_le_lowerShellLocalSigma r hV)

private theorem measurable_lowerSigma_eval {r : ℤ} {U : Set (Vec d)}
    {n : ℤ} {x : Vec d} (hn : n ≤ r) (hx : x ∈ U) :
    @Measurable (ShellSequence d) (Mat d) (lowerSigma r U) inferInstance (fun j => j n x) := by
  apply Measurable.of_comap_le
  rw [lowerSigma, restrictionSigma_eq_iSup]
  exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))

private theorem exists_open_expanded_windows {a t : ℝ} (ha : 0 < a) (ht : 1 < t)
    {U V : Set (Vec d)} (hsep : ∀ ⦃x y⦄, x ∈ U → y ∈ V → a ≤ vecNorm (x - y)) :
    ∃ U' V' : Set (Vec d), IsOpen U' ∧ IsOpen V' ∧
      (∀ x ∈ U, t • x ∈ U') ∧ (∀ y ∈ V, t • y ∈ V') ∧
      ∀ ⦃x y⦄, x ∈ U' → y ∈ V' → a ≤ vecNorm (x - y) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  let δ := (t - 1) * a / 2
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr ht) ha) (by norm_num)
  let W (S : Set (Vec d)) := e ⁻¹' Metric.thickening δ ((fun u => e (t • u)) '' S)
  have hopen (S : Set (Vec d)) : IsOpen (W S) :=
    Metric.isOpen_thickening.preimage e.continuous
  have hmem {S : Set (Vec d)} (u) (hu : u ∈ S) : t • u ∈ W S :=
    Metric.self_subset_thickening hδ _ ⟨u, hu, rfl⟩
  refine ⟨W U, W V, hopen U, hopen V, hmem, hmem, ?_⟩
  intro x y hx hy
  obtain ⟨_, ⟨u, hu, rfl⟩, hxu⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨_, ⟨v, hv, rfl⟩, hyv⟩ := Metric.mem_thickening_iff.mp hy
  have he (p q : Vec d) : dist (e p) (e q) = vecNorm (p - q) := by
    rw [dist_eq_norm, ← map_sub]
    rfl
  have huv : t * a ≤ dist (e (t • u)) (e (t • v)) := by
    rw [he, ← smul_sub, Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_pos (zero_lt_one.trans ht)]
    exact mul_le_mul_of_nonneg_left (hsep hu hv) (zero_lt_one.trans ht).le
  have htri := dist_triangle4 (e (t • u)) (e x) (e y) (e (t • v))
  rw [dist_comm (e (t • u)) (e x), he x y] at htri
  dsimp [δ] at hxu hyv
  linarith

private theorem tendsto_integral_boundedContinuous_comp {Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → E} {x : Ω → E}
    (hX : ∀ n, Measurable (X n)) (hx : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂μ) atTop (𝓝 (∫ ω, f (x ω) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (hX n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun ω => f.norm_coe_le_norm (X n ω))
    (ae_of_all _ fun ω => (f.continuous.tendsto _).comp (hx ω))

private theorem integral_factorization_of_indep_limit {Ω E F : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → E} {Y : ℕ → Ω → F}
    {x : Ω → E} {y : Ω → F} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hx : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (hy : ∀ ω, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (hind : ∀ n, IndepFun (X n) (Y n) μ) (f : E →ᵇ ℝ) (g : F →ᵇ ℝ) :
    (∫ ω, f (x ω) * g (y ω) ∂μ) = (∫ ω, f (x ω) ∂μ) * (∫ ω, g (y ω) ∂μ) := by
  let fg : E × F →ᵇ ℝ :=
    f.compContinuous ⟨Prod.fst, continuous_fst⟩ * g.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hprod n : (∫ ω, f (X n ω) * g (Y n ω) ∂μ) =
      (∫ ω, f (X n ω) ∂μ) * (∫ ω, g (Y n ω) ∂μ) :=
    (hind n).integral_fun_comp_mul_comp (hX n).aemeasurable (hY n).aemeasurable
      f.continuous.measurable.aestronglyMeasurable g.continuous.measurable.aestronglyMeasurable
  have hjoint :
      Tendsto (fun n => ∫ ω, f (X n ω) * g (Y n ω) ∂μ) atTop
        (𝓝 (∫ ω, f (x ω) * g (y ω) ∂μ)) :=
    tendsto_integral_boundedContinuous_comp (fun n => (hX n).prodMk (hY n))
      (fun ω => (hx ω).prodMk_nhds (hy ω)) fg
  have hmargin := (tendsto_integral_boundedContinuous_comp (μ := μ) hX hx f).mul
    (tendsto_integral_boundedContinuous_comp (μ := μ) hY hy g)
  simp_rw [hprod] at hjoint
  exact tendsto_nhds_unique hjoint hmargin

private theorem continuous_shellValue (j : ShellField d) : Continuous (fun x => j x) :=
  (ShellField.valuePath j).continuous

private theorem eval_expansion_tendsto
    {U : Set (Vec d)} {r : ℤ} (s : Finset (Set.Iic r × U))
    (j : ShellSequence d) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun n (p : s) => j p.1.1 (t n • (p.1.2 : Vec d))) atTop
      (𝓝 (fun (p : s) => j p.1.1 p.1.2)) := by
  refine tendsto_pi_nhds.2 fun p => ?_
  have h := (continuous_shellValue (j p.1.1)).tendsto ((1 : ℝ) • (p.1.2 : Vec d))
  simpa only [one_smul, Function.comp_def] using h.comp (ht.smul tendsto_const_nhds)

/-- Two lower-shell restrictions are independent at distance at least `√d * 3^r`. -/
theorem indep_lowerSigma_of_separated (hP : ShellLaw d gamma cstar P) (r : ℤ)
    {U V : Set (Vec d)}
    (hsep : ∀ ⦃x y⦄, x ∈ U → y ∈ V → Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y)) :
    Indep (lowerSigma r U) (lowerSigma r V) P.toMeasure := by
  have hd : 2 ≤ d := by
    obtain ⟨h, _, _, _, _⟩ := hP
    exact h.dimension
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let t (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 1) := by
    simpa only [t, add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  let : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  apply (IndepFun_iff_Indep
    (fun (j : ShellSequence d) (p : Set.Iic r × U) => j p.1 p.2)
    (fun (j : ShellSequence d) (p : Set.Iic r × V) => j p.1 p.2) P.toMeasure).mp
  apply process_indepFun_process_of_bcf
  · intro p
    exact ((ShellField.measurable_eval (p.2 : Vec d)).comp
      (ShellField.measurable_shellCoordinate p.1)).aemeasurable
  · intro p
    exact ((ShellField.measurable_eval (p.2 : Vec d)).comp
      (ShellField.measurable_shellCoordinate p.1)).aemeasurable
  intro s q f g
  let X (n : ℕ) (j : ShellSequence d) (p : s) := j p.1.1 (t n • (p.1.2 : Vec d))
  let Y (n : ℕ) (j : ShellSequence d) (p : q) := j p.1.1 (t n • (p.1.2 : Vec d))
  have hX (n : ℕ) : Measurable (X n) := Measurable.of_eval fun p =>
    (ShellField.measurable_eval (t n • (p.1.2 : Vec d))).comp
      (ShellField.measurable_shellCoordinate p.1.1)
  have hY (n : ℕ) : Measurable (Y n) := Measurable.of_eval fun p =>
    (ShellField.measurable_eval (t n • (p.1.2 : Vec d))).comp
      (ShellField.measurable_shellCoordinate p.1.1)
  refine integral_factorization_of_indep_limit hX hY
    (fun j => eval_expansion_tendsto s j ht) (fun j => eval_expansion_tendsto q j ht) ?_ f g
  intro n
  have htn : 1 < t n := lt_add_of_pos_right _ (by positivity)
  obtain ⟨U', V', hU', hV', hU, hV, hsep'⟩ :=
    exists_open_expanded_windows (mul_pos (Real.sqrt_pos.2 hdpos) (by positivity)) htn hsep
  have hlocalX : @Measurable _ _ (lowerSigma r U') _ (X n) := by
    let : MeasurableSpace (ShellSequence d) := lowerSigma r U'
    exact Measurable.of_eval fun p =>
      measurable_lowerSigma_eval p.1.1.property (hU _ p.1.2.property)
  have hlocalY : @Measurable _ _ (lowerSigma r V') _ (Y n) := by
    let : MeasurableSpace (ShellSequence d) := lowerSigma r V'
    exact Measurable.of_eval fun p =>
      measurable_lowerSigma_eval p.1.1.property (hV _ p.1.2.property)
  exact (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_right
      (indep_of_indep_of_le_left
        (indep_lowerSigma_of_isOpen hP r hU' hV' hsep') hlocalX.comap_le) hlocalY.comap_le)

/-- The lower-shell σ-algebras of mutually separated Borel windows are jointly independent. -/
theorem iIndep_lowerSigma_of_separated {ι : Type*} (hP : ShellLaw d gamma cstar P) (r : ℤ)
    (U : ι → Set (Vec d)) (_hU : ∀ i, MeasurableSet (U i))
    (hsep : Pairwise fun i j =>
      ∀ ⦃x y⦄, x ∈ U i → y ∈ U j → Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y)) :
    iIndep (fun i => lowerSigma r (U i)) P.toMeasure := by
  classical
  rw [iIndep_iff]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro events hevents
    let W := ⋃ k ∈ s, U k
    have hW (k : ι) (hk : k ∈ s) : U k ⊆ W :=
      fun _ hx => Set.mem_iUnion₂.2 ⟨k, hk, hx⟩
    have hsepW : ∀ ⦃x y⦄, x ∈ U i → y ∈ W →
        Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y) := by
      intro x y hx hy
      obtain ⟨k, hk, hy⟩ := Set.mem_iUnion₂.1 hy
      have hik : i ≠ k := fun he => hi (by simpa only [he] using hk)
      exact hsep hik hx hy
    have hs (k : ι) (hk : k ∈ s) : MeasurableSet[lowerSigma r (U k)] (events k) :=
      hevents k (Finset.mem_insert_of_mem hk)
    have hms : MeasurableSet[lowerSigma r W] (⋂ k ∈ s, events k) :=
      @Finset.measurableSet_biInter _ _ (lowerSigma r W) _ s fun k hk =>
        restrictionSigma_mono Set.Subset.rfl (hW k hk) _ (hs k hk)
    have h := (Indep_iff _ _ _).1 (indep_lowerSigma_of_separated hP r hsepW)
      (events i) (⋂ k ∈ s, events k) (hevents i (Finset.mem_insert_self i s)) hms
    rw [Finset.set_biInter_insert, Finset.prod_insert hi, h, ih hs]

end SpontaneousStochasticity.Shell
