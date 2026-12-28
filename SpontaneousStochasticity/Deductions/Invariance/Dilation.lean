module

public import SpontaneousStochasticity.Interfaces.Autocorr
public import SpontaneousStochasticity.Interfaces.Coverage.Dilation
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Shell.Actions
public import SpontaneousStochasticity.Shell.Restrictions
import SpontaneousStochasticity.Deductions.Invariance.Correlation
import SpontaneousStochasticity.Deductions.Invariance.Sample
import SpontaneousStochasticity.Coverage.Dilation.Annealed
import SpontaneousStochasticity.Coverage.Dilation.Subsequence
import SpontaneousStochasticity.DissipationTheorem.OrbitEnergy
public import SpontaneousStochasticity.PathResults.Interfaces.Laws
import SpontaneousStochasticity.Deductions.Chain.Viscous
import SpontaneousStochasticity.Deductions.Event.Selection

/-! # Annealed dilation through the two-particle formula -/

public section

namespace SpontaneousStochasticity.Deductions.Invariance

open Algsuperdiff.Frozen.Assumptions Filter Homogenization Homogenization.Book.Ch02
open MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open Interfaces.Autocorr Interfaces.Coverage Interfaces.Event Interfaces.Invariance
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ} {γ : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem annealed_pair_dilation
    (hCovA : limitCovarianceAStmt) (hCovB : limitCovarianceBStmt)
    (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1 / 32)
    (hDil : ∀ m : ℤ, MeasurePreserving (Shell.dilate γ m) P.toMeasure P.toMeasure)
    (hNeg : MeasurePreserving ShellField.negateSequence P.toMeasure P.toMeasure)
    {A : Set (ShellSequence d)} (hA : MeasurableSet A) (hAf : P.toMeasure A = 1)
    {hreg : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : selectedOnEvent hd hg hreg L)
    {f F : WholeL2 d} {m : ℕ} (hF : (⇑F) =ᵐ[volume] dilatedScalarDatum (⇑f) m) (t : ℝ≥0)
    (hfm : Integrable (fun j => pairCorrelation F
      (Real.toNNReal ((3 : ℝ) ^ ((2 - γ) * (m : ℝ))) * t) (L j 0))
      (P.toMeasure.comap Subtype.val))
    (hf : Integrable (fun j => pairCorrelation f t (L j 0)) (P.toMeasure.comap Subtype.val)) :
    let clock := Real.toNNReal ((3 : ℝ) ^ ((2 - γ) * (m : ℝ)))
    (∫ j, pairCorrelation F (clock * t) (L j 0) ∂P.toMeasure.comap Subtype.val) =
      ∫ j, pairCorrelation f t (L j 0) ∂P.toMeasure.comap Subtype.val := by
  intro clock
  let threshold : ℤ → ℕ+ → ShellSequence d → ℝ≥0∞ := fun _ _ _ => 0
  let exits : ℤ → ℕ+ → Set (ShellSequence d) := fun _ _ => univ
  let B := omegaStar γ 0 A threshold exits
  obtain ⟨hB, hBf, hBA⟩ := full_dilation_hull hA hAf hDil hNeg
  have hInv := hCovA γ 0 A threshold exits (m : ℤ)
  let i : B → A := inclusion hBA
  let D (j : B) : A := i ⟨Shell.dilate γ (m : ℤ) j.1,
    show j.1 ∈ Shell.dilate γ (m : ℤ) ⁻¹' B from hInv.symm ▸ j.2⟩
  let LB (j : B) := L (i j)
  have hs : selectedOnEvent hd hg (hBA.trans hreg) LB := fun j => hL (i j)
  have hpi := preserving_full_subtypes hA hAf hB hBf (MeasurePreserving.id P.toMeasure) i
    (fun _ => rfl)
  have hpD := preserving_full_subtypes hA hAf hB hBf (hDil (m : ℤ)) D (fun _ => rfl)
  let μ := P.toMeasure.comap (Subtype.val : A → ShellSequence d)
  let ν := P.toMeasure.comap (Subtype.val : B → ShellSequence d)
  have pull {Q : B → A} (hQ : MeasurePreserving Q ν μ)
      {g : A → ℝ} (hi : Integrable g μ) : (∫ j, g j ∂μ) = ∫ j, g (Q j) ∂ν := by
    have hm : AEStronglyMeasurable g (ν.map Q) := hQ.map_eq.symm ▸ hi.aestronglyMeasurable
    simpa only [hQ.map_eq] using integral_map hQ.measurable.aemeasurable hm
  calc
    _ = ∫ j : B, pairCorrelation F (clock * t) (L (i j) 0) ∂ν := pull hpi hfm
    _ = ∫ j : B, pairCorrelation f t (L (D j) 0) ∂ν := by
      apply integral_congr_ae
      refine ae_of_all _ fun j => ?_
      obtain ⟨hj, hcov⟩ := hCovB hd γ 0 hg A threshold exits (hBA.trans hreg) LB hs j (m : ℤ) 0
      rw [Int.cast_natCast, smul_zero] at hcov
      change Scale.affinePullbackLaw 0 ((3 : ℝ) ^ (m : ℤ)) clock (L (i j) 0) =
        L (D j) 0 at hcov
      change pairCorrelation F (clock * t) (L (i j) 0) = pairCorrelation f t (L (D j) 0)
      rw [pairCorrelation_dilated hF, hcov]
    _ = _ := (pull hpD hf).symm

/-- Proposition 11.2. Dilation acts on the two independent paths in the
autocorrelation formula. At the inverse clock, continuity gives vanishing
mean loss, and one deterministic subsequence works at all times and both signs. -/
theorem dissDilationStmt_holds (hI : dissInvarianceIiStmt) (hAuto : autocorrelationStmt)
    (hCovA : limitCovarianceAStmt) (hCovB : limitCovarianceBStmt)
    (hShell : ∀ {d : ℕ} {gamma cstar : ℝ} (P : ProbabilityMeasure (ShellSequence d))
      (_hP : ShellLaw d gamma cstar P),
      (∀ v : Vec d, MeasurePreserving (ShellField.translateSequence v) P.toMeasure P.toMeasure ∧
        Function.Bijective (ShellField.translateSequence (d := d) v)) ∧
      (∀ l : ℤ, MeasurePreserving (Shell.dilate gamma l) P.toMeasure P.toMeasure ∧
        Function.Bijective (Shell.dilate (d := d) gamma l)) ∧
      (MeasurePreserving ShellField.negateSequence P.toMeasure P.toMeasure ∧
        Function.Bijective (ShellField.negateSequence (d := d))) ∧
      (∀ (l l' : ℤ) (j : ShellSequence d),
        Shell.dilate gamma l (Shell.dilate gamma l' j) = Shell.dilate gamma (l + l') j) ∧
      (∀ (v : Vec d) (l : ℤ) (j : ShellSequence d),
        Shell.dilate gamma l (ShellField.translateSequence ((3 : ℝ) ^ l • v) j) =
          ShellField.translateSequence v (Shell.dilate gamma l j)) ∧
      (∀ (v : Vec d) (j : ShellSequence d),
        ShellField.translateSequence v (ShellField.negateSequence j) =
          ShellField.negateSequence (ShellField.translateSequence v j)) ∧
      (∀ (l : ℤ) (j : ShellSequence d),
        Shell.dilate gamma l (ShellField.negateSequence j) = ShellField.negateSequence (Shell.dilate gamma l j)) ∧
      Measurable (fun p : ShellSequence d × Vec d => ShellField.translateSequence p.2 p.1) ∧
      ∀ r : ℤ, Indep (Shell.lowerSigma r (univ : Set (Vec d))) (Shell.upperSigma r) P.toMeasure ∧
        ∀ (k : ℕ) (U : Fin k → Set (Vec d)), (∀ i, MeasurableSet (U i)) →
          (Pairwise fun i j =>
            ∀ ⦃x y⦄, x ∈ U i → y ∈ U j → Real.sqrt (d : ℝ) * (3 : ℝ) ^ r ≤ vecNorm (x - y)) →
          iIndep (fun i => Shell.lowerSigma r (U i)) P.toMeasure)
    (hv : PathResults.viscousLawsStmt) : dissDilationStmt := by
  intro d hd cstar hcstar
  obtain ⟨γ₀, hauto⟩ := hAuto d hd cstar hcstar
  refine ⟨γ₀, ?_⟩
  intro γ hγ P hP hg viscous hvis A hreg L hA E
  have hAm := hA.2.1
  have hAf := hA.2.2.1
  have hDil (m : ℤ) := ((hShell P hP).2.1 m).1
  have hNeg := (hShell P hP).2.2.1.1
  have he : viscous = Viscous.livePathLawFor hd hg := by
    funext j ν
    exact Chain.identify hd hg j ν hv (hvis j ν)
  have hCan : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hreg L := he ▸ hA
  have hsel := canonical_selected hd hg hCan
  have hLm := Event.selected_measurable hv hd hg hreg L hsel
  have huniq := (hI.2 d hd γ hg).2 P A hreg L hCan
  let S : A → StronglyContinuousContractionSemigroup E := fun j => (huniq j).exists.choose
  have hS (j : A) : isWholeSpacePathSemigroup (L j) (S j) := (huniq j).exists.choose_spec
  let μ := P.toMeasure.comap (Subtype.val : A → ShellSequence d)
  let : IsProbabilityMeasure μ := Coverage.dilation_sample_probability hAm hAf
  refine ⟨S, hS, fun f => ?_⟩
  let F (m : ℕ) : E := (Coverage.dilation_datum_existsUnique f m).exists.choose
  have hF (m : ℕ) : (⇑(F m)) =ᵐ[volume] dilatedScalarDatum (⇑f) m :=
    (Coverage.dilation_datum_existsUnique f m).exists.choose_spec
  have hFn (m : ℕ) : ‖F m‖ = ‖f‖ := Coverage.dilation_norm_eq (hF m)
  have henergy (t : ℝ≥0) (ht : 0 < t) (m : ℕ) :
      let clock := Real.toNNReal ((3 : ℝ) ^ ((2 - γ) * (m : ℝ)))
      (∫ j, ‖S j (clock * t) (F m)‖ ^ 2 ∂μ) = ∫ j, ‖S j t f‖ ^ 2 ∂μ := by
    intro clock
    have hc : 0 < clock := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    obtain ⟨_, hpairF, heF⟩ := (hauto γ hγ P hP (F m) (clock * t) (mul_pos hc ht)
      P.toMeasure (Or.inl rfl)).2 A hreg L hCan S hS
    obtain ⟨_, hpairf, hef⟩ := (hauto γ hγ P hP f t ht P.toMeasure (Or.inl rfl)).2
      A hreg L hCan S hS
    exact heF.trans ((annealed_pair_dilation hCovA hCovB hd hg hDil hNeg hAm hAf hsel
      (hF m) t hpairF hpairf).trans hef.symm)
  have hInt (t : ℝ≥0) (g : E) : Integrable (fun j => ‖S j t g‖ ^ 2) μ :=
    Coverage.dilation_energy_integrable S hLm hS t g
  have hLoss (t : ℝ≥0) (m : ℕ) : Integrable (fun j => ‖F m‖ ^ 2 - ‖S j t (F m)‖ ^ 2) μ :=
    (integrable_const _).sub (hInt t (F m))
  have hg2 : γ < 2 := hg.2.trans_lt (by norm_num)
  have hmean (t : ℝ≥0) (ht : 0 < t) :=
    Coverage.dilation_mean_loss S hLm hS hg2 f F hFn henergy ht
  refine ⟨F, fun m => ⟨hF m, hFn m⟩, ?_, ?_⟩
  · intro mu hmu
    have he : mu = P.toMeasure := hmu.elim id fun h => h.trans hNeg.map_eq
    rw [he]
    intro sampleLaw energy loss t ht
    exact ⟨fun m => ⟨hInt _ _, hInt _ _, henergy t ht m⟩, hLoss t, hmean t ht⟩
  · intro hf
    apply Coverage.dilation_subsequence hP hAm hAf S F (fun m => (hFn m).trans hf)
      (fun t m => DissipationTheorem.dissipation_retained_measurable L hLm S hS (F m) t)
    · intro t m
      simpa only [hFn, hf, one_pow] using hLoss t m
    · intro t ht
      simpa only [hFn, hf, one_pow] using hmean t ht

end

end SpontaneousStochasticity.Deductions.Invariance
