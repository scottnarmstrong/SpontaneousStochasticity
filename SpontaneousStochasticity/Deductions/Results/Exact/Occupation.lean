module

public import SpontaneousStochasticity.Deductions.Results.Exits
import SpontaneousStochasticity.Deductions.Invariance.Sample
import SpontaneousStochasticity.SelectionGrid.Hull
import SpontaneousStochasticity.PathModulus.PolarityTransfer
import SpontaneousStochasticity.Viscous.Data.Freezing

/-! # Occupation identities, logarithmic path modulus and polarity -/

public section

namespace SpontaneousStochasticity.Deductions.Results

open Filter Homogenization MarkovProcess MeasureTheory Set PathResults Viscous
open Interfaces.Gridselect Interfaces.Event Interfaces.Lpselect
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal Topology

/-- Proposition 2.9. On one full event, for both signs and every start, the killed
resolvent is the discounted occupation, null sets have zero discounted occupation,
the paths obey a uniform logarithmic modulus and points are polar at positive times,
so time marginals and finite path restrictions are atomless. -/
theorem occupationModulus (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∃ g : Ioc (0 : ℝ) (1/32), ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1),
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1, hγ.2.trans g.2.2⟩
      ∃ C : ℝ, 0 < C ∧
        ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
          ∃ (F : Set (ShellSequence d)) (hF : F ⊆ OmegaReg d γ) (L : F → Family d),
            MeasurableSet F ∧ P.toMeasure F = 1 ∧ SignInvariant F ∧
            (∀ m : ℤ, Shell.dilate γ m ⁻¹' F = F) ∧ selectedOnEvent hd hg hF L ∧
            ∀ (j : F) (x : Vec d),
              (∀ (M : ℕ+), x ∈ (triadicCube d M : Set (Vec d)) →
                ∀ (lam : ℝ) (hlam : 0 < lam) (f : C(Vec d, ℝ)),
                  (∀ y ∉ (triadicCube d M : Set (Vec d)), f y = 0) →
                  ∃! u, isZeroKilledResolvent hd hg ⟨j.1, hF j.2⟩ 0 (pow_pos zero_lt_three M.val)
                    ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u ∧
                    u x = ∫ w, Viscous.occupationIntegral (triadicCube d M : Set (Vec d)) lam f w
                      ∂(L j x).toMeasure) ∧
              (∀ Z : Set (Vec d), MeasurableSet Z → volume Z = 0 →
                (∫⁻ w, (∫⁻ t in Ici (0 : ℝ),
                  ENNReal.ofReal (Real.exp (-t)) * Z.indicator (fun _ => (1 : ℝ≥0∞)) (w t.toNNReal))
                  ∂(L j x).toMeasure) = 0) ∧
              (∀ T : ℝ≥0, 0 < T → ∀ᵐ w ∂(L j x).toMeasure,
                limsup (fun δ : ℝ =>
                  ⨆ (s : ℝ≥0) (t : ℝ≥0) (_ : s < t) (_ : t ≤ T) (_ : (t : ℝ) - (s : ℝ) ≤ δ),
                    ENNReal.ofReal (euclideanNorm (w t - w s) /
                      (δ ^ (1 / (2 - γ)) * (Real.log (2 / δ)) ^ ((1 - γ) / (2 - γ)))))
                  (𝓝[>] (0 : ℝ)) ≤ ENNReal.ofReal C) ∧
              (∀ y, (L j x).toMeasure {w | ∃ t : ℝ≥0, 0 < t ∧ w t = y} = 0) ∧
              ∀ T : ℝ≥0, 0 < T →
                (∀ y, (L j x).toMeasure {w | w T = y} = 0) ∧
                ∀ v : C(Icc (0 : ℝ≥0) T, Vec d),
                  (L j x).toMeasure {w | ∀ t : Icc (0 : ℝ≥0) T, w t.1 = v t} = 0 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g₁, p, b, D, a, hb, hD, ha, h⟩ := commonEvent d hd cstar hcstar
  obtain ⟨κ, hκ, g₂, hlat⟩ := lattice d cstar hd hcstar
  let g : Ioc (0 : ℝ) (1/32) :=
    ⟨min g₁.1 g₂.1, lt_min g₁.2.1 g₂.2.1, (min_le_left _ _).trans g₁.2.2⟩
  refine ⟨g, ?_⟩
  intro γ hγ hg
  have hγ₁ : 0 < γ ∧ γ ≤ g₁.1 := ⟨hγ.1, hγ.2.trans (min_le_left _ _)⟩
  have hγ₂ : 0 < γ ∧ γ ≤ g₂.1 := ⟨hγ.1, hγ.2.trans (min_le_right _ _)⟩
  obtain ⟨c, k, hc, hk, hgrid⟩ := h γ hγ₁
  obtain ⟨C, hC, hmod⟩ := logarithmic_of_grid hd hg hc.1 hc.2
  refine ⟨C, hC, ?_⟩
  intro P hP
  obtain ⟨_, B, A, hBA, E, hE, L, hfinal, hsub, _, hlim, hselected⟩ := hgrid P hP
  obtain ⟨S, hSm, hSp, hSr, hSl⟩ := hlat γ hγ₂ P hP
  have hESm : MeasurableSet (E ∩ S) := hfinal.1.inter hSm
  have hEae : ∀ᵐ j ∂P.toMeasure, j ∈ E :=
    (mem_ae_iff_prob_eq_one hfinal.1).mpr hfinal.2.1
  have hSae : ∀ᵐ j ∂P.toMeasure, j ∈ S :=
    (mem_ae_iff_prob_eq_one hSm).mpr hSp
  have hESp : P.toMeasure (E ∩ S) = 1 :=
    (mem_ae_iff_prob_eq_one hESm).mp (hEae.and hSae)
  let F := selectionSymmetryHull γ (E ∩ S)
  obtain ⟨hFm, hFp, hsubF, hFs, hFd⟩ :=
    SelectionGrid.selectionSymmetryHullStmt_cond γ cstar P hP (E ∩ S) hESm hESp
  have hFE : F ⊆ E := fun _ hj => (hsubF hj).1
  have hFS : F ⊆ S := fun _ hj => (hsubF hj).2
  have hF := hFE.trans hE
  let e (j : F) : E := ⟨j.1, hFE j.2⟩
  let W (j : F) : Family d := L (e j)
  have hL := Invariance.canonical_selected hd hg hlim
  have hEB : E ⊆ B := fun _ hj => (hsub hj).1
  have hpos : 0 < κ / (4 * (d : ℝ)) := by
    have := hκ.1
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨F, hF, W, hFm, hFp, hFs, hFd, fun j => hL (e j), ?_⟩
  intro j x
  have hpolar := (hselected (e j)).1.2.2.2 x
  refine ⟨occupationModulusI d hd γ hg P B E hE L hL hBA.1 hEB (e j) x,
    nullAtLimit d hd γ hg ⟨j.1, hF j.2⟩ _ hpos (hSl _ (hFS j.2)) (W j) (hL (e j)) x,
    ?_, hpolar, ?_⟩
  · intro T hT
    have hm := hmod k hk ⟨j.1, hF j.2⟩
      (hBA.2.2.2.2 _ (hsub (hFE j.2))) false (W j) (hL (e j)) T x
    filter_upwards [hm] with w hw
    obtain ⟨δ₀, hδ₀, hw⟩ := hw
    apply limsup_le_of_le isCobounded_le_of_bot
    filter_upwards [Ioc_mem_nhdsGT (lt_min hδ₀ zero_lt_one)] with δ hδ
    have hδ₁ : δ ≤ 1 := hδ.2.trans (min_le_right _ _)
    have hlog : 0 < Real.log (2 / δ) :=
      Real.log_pos ((lt_div_iff₀ hδ.1).mpr (by linarith))
    have hden : 0 < δ ^ (1 / (2 - γ)) * (Real.log (2 / δ)) ^ ((1 - γ) / (2 - γ)) :=
      mul_pos (Real.rpow_pos_of_pos hδ.1 _) (Real.rpow_pos_of_pos hlog _)
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst =>
      iSup_le fun ht => iSup_le fun hdist => ?_
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hden).mpr
    simpa only [SpontaneousStochasticity.Viscous.viscous_vecNorm_eq_euclideanNorm, mul_assoc]
      using hw δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ s t hst ht hdist
  · intro T hT
    have htime (y : Vec d) : (W j x).toMeasure {w | w T = y} = 0 :=
      nonpos_iff_eq_zero.mp ((PathModulus.measure_timeAtom_le_positiveHit (W j x) y hT).trans_eq
        (hpolar y))
    exact ⟨htime, fun v => nonpos_iff_eq_zero.mp
      ((PathModulus.measure_pathAtom_le_timeAtom (W j x) T v).trans_eq (htime _))⟩

end SpontaneousStochasticity.Deductions.Results
