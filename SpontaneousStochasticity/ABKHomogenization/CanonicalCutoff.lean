module

public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.ClassicalGradient
public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
public import Algsuperdiff.Section3.Cutoff.Limit
import Algsuperdiff.Section4.Provider.Homogenization.HomSeamProviderFinal

/-! # The finite-cutoff comparison with the canonical diffusivity

Retain the scalar of the ABK renormalization assembly as it passes through
the quantitative comparison. The scalar is the annealed-limit diffusivity
throughout, and one error and event serve every finite cutoff.

Ported from scottnarmstrong/Superdiffusion@880be9a90376a8fcf233b71d2716d55be46e9b5f: Algsuperdiff/Section4/Provider/Homogenization/HomSeamSpineBudget.lean
Ported from scottnarmstrong/Superdiffusion@880be9a90376a8fcf233b71d2716d55be46e9b5f: Algsuperdiff/Section4/Provider/Homogenization/HomSeamSupClauseProvider.lean
Ported from scottnarmstrong/Superdiffusion@880be9a90376a8fcf233b71d2716d55be46e9b5f: Algsuperdiff/Section4/Provider/Homogenization/HomSeamCompositionCcg.lean
-/

public section

namespace SpontaneousStochasticity.ABKHomogenization

open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Homogenization
open Homogenization Homogenization.Book Homogenization.Book.Ch03
open Homogenization.Book.Ch03.ABK26 MeasureTheory
open scoped ENNReal

noncomputable section

private theorem canonicalCutoff_of_display (d : ℕ) [NeZero d] (cstar : ℝ)
    (hcstar : 0 < cstar) {Cgap Cabs C0 : ℝ} (hCgap : 0 ≤ Cgap) (hCabs : 0 ≤ Cabs)
    (hC0 : 1 ≤ C0) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ 0 < C ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
        ∀ Kabs : ℝ, 0 ≤ Kabs → Kabs ≤ Cabs * |Real.log M.gamma| →
          ∀ Y : Cutoff.CutoffSample d → ℝ≥0∞, Measurable Y →
            ∀ (m : ℤ) (sb : {s : ℝ // 0 < s}),
              StepOneDisplayAt M Cgap Y m sb C0 →
              (∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
                HomSpineClauseSupplierAtGrad M Cgap Y m sb
                  ((Annealed.sigmaBar M m : ℝ)) Kabs omega) →
              let sigmaBar : ℝ := Annealed.sigmaBar M m
                ∃ EB : Cutoff.CutoffSample d → ℝ,
                  (∀ omega, 0 ≤ EB omega) ∧ Measurable EB ∧
                  (∀ p : ℝ, 1 ≤ p → p ≤ C⁻¹ * M.gamma⁻¹ * |Real.log M.gamma|⁻¹ →
                    (∫⁻ omega, ENNReal.ofReal (EB omega) ^ p
                        ∂(Cutoff.cutoffSampleLaw M).toMeasure) ≤
                      ENNReal.ofReal
                          (C * (Real.sqrt p + Real.sqrt |Real.log M.gamma|) *
                            Real.sqrt M.gamma * |Real.log M.gamma| ^ (3 : ℕ)) ^ p) ∧
                  ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
                    ∀ L : ℤ, m ≤ L →
                      ∀ (u v h : H1Function (openCubeSet (originCube d m)))
                        (g : Vec d → Vec d) (Kg Kh KhInf : ℝ),
                        IsDirichletSolutionOn
                            (Cutoff.coefficientCutoff M.nu L omega).toCoeffField
                            (originCube d m) u h g →
                        IsDirichletSolutionOn
                            (fun _ => sigmaBar • (1 : Mat d)) (originCube d m) v h g →
                        HolderSeminormBoundOn (openCubeSet (originCube d m))
                            (1 / 2) Kg g →
                        HolderSeminormBoundOn (openCubeSet (originCube d m))
                            (1 / 2) Kh h.grad →
                        (∀ x ∈ openCubeSet (originCube d m), ‖h.grad x‖ ≤ KhInf) →
                        HasGradientOn (openCubeSet (originCube d m)) h.toFun h.grad →
                        (∀ᵐ x ∂(volume.restrict (openCubeSet (originCube d m))),
                          Real.rpow (3 : ℝ) (-(m : ℝ)) * |u.toFun x - v.toFun x| ≤
                            EB omega *
                              (sigmaBar⁻¹ * Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kg +
                                (KhInf + Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kh))) ∧
                          |volumeAverage (openCubeSet (originCube d m))
                                (fun y => M.nu * vecNormSq (u.grad y)) -
                              volumeAverage (openCubeSet (originCube d m))
                                (fun y => sigmaBar * vecNormSq (v.grad y))| ≤
                            EB omega *
                              (Real.sqrt sigmaBar⁻¹ * Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kg +
                                  Real.sqrt sigmaBar *
                                    (KhInf + Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kh)) ^
                                (2 : ℕ) := by
  obtain ⟨gamma0, C, hgamma0, hC, hwit⟩ :=
    exists_spine_defect_witness_of_displayBudget d cstar hcstar hCgap hCabs hC0
  refine ⟨gamma0, C, hgamma0, hC, ?_⟩
  intro M hcs hgamma Kabs hKabs hKbud Y hYm m sb hdisp hclauses
  obtain ⟨EB, hEB0, hEBm, hEBmom, hlink⟩ :=
    hwit M hcs hgamma Kabs hKabs hKbud Y hYm m sb hdisp
  have hsig := (Annealed.sigmaBar M m).2
  refine ⟨EB, hEB0, hEBm, hEBmom, ?_⟩
  refine (hlink.and hclauses).mono ?_
  rintro omega ⟨hlk, hsupply⟩ L hL u v h g Kg Kh KhInf hsol hcomp hKg hKh hKhInf hgrad
  obtain ⟨D, hD0, hDdom, hC3, hC4⟩ :=
    hsupply L hL u v h g Kg Kh KhInf hsol hcomp hKg hKh hKhInf hgrad
  have hKD : Kabs * D ≤ EB omega := hlk D hD0 hDdom
  have hbr : 0 ≤ dataBracket ((Annealed.sigmaBar M m : ℝ))
      (Real.rpow 3 ((m : ℝ) / 2)) Kg KhInf Kh :=
    dataBracket_nonneg_of_binders (h := h) (g := g) hsig hKg hKh hKhInf
  refine ⟨hC3.mono fun x hx => hx.trans ?_, hC4.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hKD hbr
  · exact mul_le_mul_of_nonneg_right hKD (sq_nonneg _)

private theorem canonicalCutoff_of_bundle (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) {Cst Cgap Cabs Ctop : ℝ}
    {KabsF : ABKModel d → ℝ} (hCst : 1 ≤ Cst) (hCgap : 0 ≤ Cgap) (hCabs : 0 ≤ Cabs)
    (hKabs : ∀ M : ABKModel d, 4 ≤ |Real.log M.gamma| → 0 ≤ KabsF M)
    (hKbud : ∀ M : ABKModel d, 4 ≤ |Real.log M.gamma| →
      KabsF M ≤ Cabs * |Real.log M.gamma|) (hCtop : 0 ≤ Ctop) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ 0 < C ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
        ∀ X : Cutoff.CutoffSample d → ℕ∞, Measurable X →
          (∀ N : ℕ,
            (Cutoff.cutoffSampleLaw M).toMeasure {omega | (N : ℕ∞) ≤ X omega} ≤
              ENNReal.ofReal (Cst *
                Real.exp (-((1 - homAlpha M) ^ (2 : ℕ) * ((N : ℝ) - Cst)) /
                  (Cst * M.gamma)))) →
          ∀ hs : 0 < homS M, ∀ m : ℤ,
            (∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
              SpineDatumCoarseGrainingRecutFluxHalfSupGrad M Cgap
                (seamEnlargedY M m Ctop (homMinimalScaleFactor (1 - homAlpha M) X)) m
                (homSeamBase M hs) ((Annealed.sigmaBar M m : ℝ))
                (Annealed.sigmaBar M m).2 (KabsF M) omega) →
            let sigmaBar : ℝ := Annealed.sigmaBar M m
              ∃ EB : Cutoff.CutoffSample d → ℝ,
                (∀ omega, 0 ≤ EB omega) ∧ Measurable EB ∧
                (∀ p : ℝ, 1 ≤ p → p ≤ C⁻¹ * M.gamma⁻¹ * |Real.log M.gamma|⁻¹ →
                  (∫⁻ omega, ENNReal.ofReal (EB omega) ^ p
                      ∂(Cutoff.cutoffSampleLaw M).toMeasure) ≤
                    ENNReal.ofReal
                        (C * (Real.sqrt p + Real.sqrt |Real.log M.gamma|) *
                          Real.sqrt M.gamma * |Real.log M.gamma| ^ (3 : ℕ)) ^ p) ∧
                ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
                  ∀ L : ℤ, m ≤ L →
                    ∀ (u v h : H1Function (openCubeSet (originCube d m)))
                      (g : Vec d → Vec d) (Kg Kh KhInf : ℝ),
                      IsDirichletSolutionOn
                          (Cutoff.coefficientCutoff M.nu L omega).toCoeffField
                          (originCube d m) u h g →
                      IsDirichletSolutionOn
                          (fun _ => sigmaBar • (1 : Mat d)) (originCube d m) v h g →
                      HolderSeminormBoundOn (openCubeSet (originCube d m))
                          (1 / 2) Kg g →
                      HolderSeminormBoundOn (openCubeSet (originCube d m))
                          (1 / 2) Kh h.grad →
                      (∀ x ∈ openCubeSet (originCube d m), ‖h.grad x‖ ≤ KhInf) →
                      HasGradientOn (openCubeSet (originCube d m)) h.toFun h.grad →
                      (∀ᵐ x ∂(volume.restrict (openCubeSet (originCube d m))),
                        Real.rpow (3 : ℝ) (-(m : ℝ)) * |u.toFun x - v.toFun x| ≤
                          EB omega *
                            (sigmaBar⁻¹ * Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kg +
                              (KhInf + Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kh))) ∧
                        |volumeAverage (openCubeSet (originCube d m))
                              (fun y => M.nu * vecNormSq (u.grad y)) -
                            volumeAverage (openCubeSet (originCube d m))
                              (fun y => sigmaBar * vecNormSq (v.grad y))| ≤
                          EB omega *
                            (Real.sqrt sigmaBar⁻¹ * Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kg +
                                Real.sqrt sigmaBar *
                                  (KhInf + Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kh)) ^
                              (2 : ℕ) := by
  obtain ⟨g1, C0, hg1, hC0, hdisp⟩ :=
    exists_ethmB_seam_moment_bound d cstar hcstar (Cgate := homGateRangeConst Cst)
      hCtop (homGateRangeConst_pos hCst)
  obtain ⟨g0, C, hg0, hC, hend⟩ :=
    canonicalCutoff_of_display d cstar hcstar (Cgap := Cgap)
      (Cabs := Cabs) (C0 := C0) hCgap hCabs hC0
  refine ⟨min g0 (min g1 (min (homGamma0Gate Cst) (1 / 81))), C,
    lt_min hg0 (lt_min hg1 (lt_min (homGamma0Gate_pos hCst) (by norm_num))), hC, ?_⟩
  intro M hcs hgamma X hX htail hs m hbundle
  have hgpos : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hg_end : M.gamma ≤ g0 := le_trans hgamma (min_le_left _ _)
  have hg_disp : M.gamma ≤ g1 :=
    le_trans hgamma (le_trans (min_le_right _ _) (min_le_left _ _))
  have hg_gate : M.gamma ≤ homGamma0Gate Cst :=
    le_trans hgamma
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hg_81 : M.gamma ≤ 1 / 81 :=
    le_trans hgamma
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hL4 : 4 ≤ |Real.log M.gamma| := four_le_absLog hgpos hg_81
  have hY0 : ∀ p : ℝ, 1 ≤ p →
      p ≤ (homGateRangeConst Cst)⁻¹ * M.gamma⁻¹ * |Real.log M.gamma|⁻¹ →
      (∫⁻ w, homMinimalScaleFactor (1 - homAlpha M) X w ^ (2 * p)
          ∂(Cutoff.cutoffSampleLaw M).toMeasure) ≤ ENNReal.ofReal 2 ^ (2 * p) := by
    intro p hp hrange
    exact homY_moment_bound_of_gamma_le M hX hCst hp hL4 hg_gate hrange htail
  have hYmeas : Measurable
      (seamEnlargedY M m Ctop (homMinimalScaleFactor (1 - homAlpha M) X)) :=
    measurable_seamEnlargedY M m Ctop (measurable_homMinimalScaleFactor _ hX)
  refine hend M hcs hg_end (KabsF M) (hKabs M hL4) (hKbud M hL4)
    (seamEnlargedY M m Ctop (homMinimalScaleFactor (1 - homAlpha M) X)) hYmeas m
    (homSeamBase M hs)
    (hdisp M hcs hg_disp hs m (homMinimalScaleFactor (1 - homAlpha M) X)
      (measurable_homMinimalScaleFactor _ hX).aemeasurable hY0 Cgap hCgap) ?_
  exact hbundle.mono fun omega hb =>
    homSpineClauseSupplierAtGrad_of_datumRecutFluxHalfSupGrad hd M Cgap
      (seamEnlargedY M m Ctop (homMinimalScaleFactor (1 - homAlpha M) X)) m
      (homSeamBase M hs) (Annealed.sigmaBar M m).2 omega hb

private theorem canonicalCutoff_of_regularity (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) {gamma0res Cgap Ctop : ℝ}
    {CabsF : ℝ → ℝ} {KabsF : ℝ → ABKModel d → ℝ} (hg0res : 0 < gamma0res)
    (hCgap : 0 ≤ Cgap) (hCabs : ∀ Creg : ℝ, 0 < Creg → 0 ≤ CabsF Creg)
    (hKabs : ∀ Creg : ℝ, 0 < Creg → ∀ M : ABKModel d, 4 ≤ |Real.log M.gamma| →
      0 ≤ KabsF Creg M)
    (hKbud : ∀ Creg : ℝ, 0 < Creg → ∀ M : ABKModel d, 4 ≤ |Real.log M.gamma| →
      KabsF Creg M ≤ CabsF Creg * |Real.log M.gamma|)
    (hCtop : 0 ≤ Ctop)
    (hcore : ∀ Creg : ℝ, 0 < Creg →
      SeamBundleOfRegularityHalfSupGradBudget d cstar gamma0res Cgap (KabsF Creg) Ctop
        Creg) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ 0 < C ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
        ∀ m : ℤ, let sigmaBarM : ℝ := Annealed.sigmaBar M m
          ∃ EB : Cutoff.CutoffSample d → ℝ,
            (∀ omega, 0 ≤ EB omega) ∧ Measurable EB ∧
            (∀ p : ℝ, 1 ≤ p → p ≤ C⁻¹ * M.gamma⁻¹ * |Real.log M.gamma|⁻¹ →
              (∫⁻ omega, ENNReal.ofReal (EB omega) ^ p
                  ∂(Cutoff.cutoffSampleLaw M).toMeasure) ≤
                ENNReal.ofReal
                    (C * (Real.sqrt p + Real.sqrt |Real.log M.gamma|) *
                      Real.sqrt M.gamma * |Real.log M.gamma| ^ (3 : ℕ)) ^ p) ∧
            ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
              ∀ L : ℤ, m ≤ L →
                ∀ (u v h : H1Function (openCubeSet (originCube d m)))
                  (g : Vec d → Vec d) (Kg Kh KhInf : ℝ),
                  IsDirichletSolutionOn
                      (Cutoff.coefficientCutoff M.nu L omega).toCoeffField
                      (originCube d m) u h g →
                  IsDirichletSolutionOn
                      (fun _ => sigmaBarM • (1 : Mat d)) (originCube d m) v h g →
                  HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kg g →
                  HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kh h.grad →
                  (∀ x ∈ openCubeSet (originCube d m), ‖h.grad x‖ ≤ KhInf) →
                  HasGradientOn (openCubeSet (originCube d m)) h.toFun h.grad →
                  (∀ᵐ x ∂(volume.restrict (openCubeSet (originCube d m))),
                      Real.rpow (3 : ℝ) (-(m : ℝ)) * |u.toFun x - v.toFun x| ≤
                        EB omega *
                          (sigmaBarM⁻¹ * Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kg +
                            (KhInf + Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kh))) ∧
                    |volumeAverage (openCubeSet (originCube d m))
                          (fun y => M.nu * vecNormSq (u.grad y)) -
                        volumeAverage (openCubeSet (originCube d m))
                          (fun y => sigmaBarM * vecNormSq (v.grad y))| ≤
                      EB omega *
                        (Real.sqrt sigmaBarM⁻¹ * Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kg +
                            Real.sqrt sigmaBarM *
                              (KhInf + Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kh)) ^
                          (2 : ℕ) := by
  obtain ⟨Cst, Creg, g1, hCst, hCreg, hg1, hreg⟩ :=
    exists_regularity_minimalScale d cstar hcstar
  obtain ⟨g0, C, hg0, hC, hend⟩ :=
    canonicalCutoff_of_bundle d hd cstar hcstar (Cst := Cst)
      (Cgap := Cgap) (Cabs := CabsF Creg) (KabsF := KabsF Creg) (Ctop := Ctop) hCst hCgap
      (hCabs Creg hCreg) (hKabs Creg hCreg) (hKbud Creg hCreg) hCtop
  obtain ⟨g2, hg2, hfin⟩ :=
    ae_ethmB_seam_ne_top d cstar hcstar (Cst := Cst) (Cgap := Cgap) (Ctop := Ctop)
      hCst hCgap hCtop
  refine ⟨min g0 (min g1 (min g2 (min gamma0res (1 / 81)))), C,
    lt_min hg0 (lt_min hg1 (lt_min hg2 (lt_min hg0res (by norm_num)))), hC, ?_⟩
  intro M hcs hgamma m
  have hgpos : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hg_end : M.gamma ≤ g0 := le_trans hgamma (min_le_left _ _)
  have hg_reg : M.gamma ≤ g1 :=
    le_trans hgamma (le_trans (min_le_right _ _) (min_le_left _ _))
  have hg_fin : M.gamma ≤ g2 :=
    le_trans hgamma
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hg_res : M.gamma ≤ gamma0res :=
    le_trans hgamma
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hg_81 : M.gamma ≤ 1 / 81 :=
    le_trans hgamma
      (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hL4 : 4 ≤ |Real.log M.gamma| := four_le_absLog hgpos hg_81
  have hs : 0 < homS M := homS_pos (by linarith only [hL4])
  obtain ⟨X, hXmeas, hXtail, hXdisp⟩ := hreg M hcs hg_reg m
  exact hend M hcs hg_end X hXmeas hXtail hs m
    (hcore Creg hCreg M hcs hg_res hs m X hXmeas
      (ae_ne_top_of_regTail M hCst hs hXtail) hXdisp
      (hfin M hcs hg_fin X hXmeas hXtail hs m))

/-- At every scale the same finite-cutoff error works for all loads and
cutoffs with the canonical ABK comparator. -/
theorem abk_canonicalCutoff_comparison (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ 0 < C ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ gamma0 →
        ∀ m : ℤ, let sigmaBarM : ℝ := Annealed.sigmaBar M m
          ∃ EB : Cutoff.CutoffSample d → ℝ,
            (∀ omega, 0 ≤ EB omega) ∧ Measurable EB ∧
            (∀ p : ℝ, 1 ≤ p → p ≤ C⁻¹ * M.gamma⁻¹ * |Real.log M.gamma|⁻¹ →
              (∫⁻ omega, ENNReal.ofReal (EB omega) ^ p
                  ∂(Cutoff.cutoffSampleLaw M).toMeasure) ≤
                ENNReal.ofReal
                    (C * (Real.sqrt p + Real.sqrt |Real.log M.gamma|) *
                      Real.sqrt M.gamma * |Real.log M.gamma| ^ (3 : ℕ)) ^ p) ∧
            ∀ᵐ omega ∂(Cutoff.cutoffSampleLaw M).toMeasure,
              ∀ L : ℤ, m ≤ L →
                ∀ (u v h : H1Function (openCubeSet (originCube d m)))
                  (g : Vec d → Vec d) (Kg Kh KhInf : ℝ),
                  IsDirichletSolutionOn
                      (Cutoff.coefficientCutoff M.nu L omega).toCoeffField
                      (originCube d m) u h g →
                  IsDirichletSolutionOn
                      (fun _ => sigmaBarM • (1 : Mat d)) (originCube d m) v h g →
                  HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kg g →
                  HolderSeminormBoundOn (openCubeSet (originCube d m)) (1 / 2) Kh h.grad →
                  (∀ x ∈ openCubeSet (originCube d m), ‖h.grad x‖ ≤ KhInf) →
                  HasGradientOn (openCubeSet (originCube d m)) h.toFun h.grad →
                  (∀ᵐ x ∂(volume.restrict (openCubeSet (originCube d m))),
                      Real.rpow (3 : ℝ) (-(m : ℝ)) * |u.toFun x - v.toFun x| ≤
                        EB omega *
                          (sigmaBarM⁻¹ * Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kg +
                            (KhInf + Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kh))) ∧
                    |volumeAverage (openCubeSet (originCube d m))
                          (fun y => M.nu * vecNormSq (u.grad y)) -
                        volumeAverage (openCubeSet (originCube d m))
                          (fun y => sigmaBarM * vecNormSq (v.grad y))| ≤
                      EB omega *
                        (Real.sqrt sigmaBarM⁻¹ * Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kg +
                            Real.sqrt sigmaBarM *
                              (KhInf + Real.rpow (3 : ℝ) ((m : ℝ) / 2) * Kh)) ^
                          (2 : ℕ) := by
  obtain ⟨gamma0, hg0, hprod⟩ := supClauseProducerAtBudgeted_holds d cstar
  let Cgap : ℝ := 1
  have hCgap : 0 < Cgap := one_pos
  by_cases hd : 2 ≤ d
  · have inst : NeZero d := ⟨by omega⟩
    obtain ⟨CcgF, Cbud, hCbud, hCcg0, hCcgDom, hbud, hclause⟩ := hprod hd inst
    have hd1 : 1 ≤ d := le_trans (by norm_num) hd
    obtain ⟨g1, Ctop, hg1, hCtop, hsupply⟩ :=
      seamSupplyFluxAtSupGradBudget_of_supClauseAt d hd1 cstar hcstar hg0 hclause
    have hppos : (0 : ℝ) < (recutExponent d hd1).exponent.toReal := by
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      rw [recutExponent_toReal]; linarith only [hdR]
    have hgeom1 : ∀ M : ABKModel d, 4 ≤ |Real.log M.gamma| →
        (1 : ℝ) ≤ coarseGrainingGeomFactor ((recutExponent d hd1).exponent.toReal)
          (homS M / 4) := by
      intro M hlog
      have hs : 0 < homS M := homS_pos (by linarith only [hlog])
      exact one_le_coarseGrainingGeomFactor hppos (by linarith only [hs])
    have hU : (0 : ℝ) ≤ stepFourSchauderConstU d := stepFourSchauderConstU_nonneg d
    have hd2 : (0 : ℝ) ≤ 288 * (d : ℝ) ^ (2 : ℕ) := by
      have hsq : (0 : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := sq_nonneg _
      linarith only [hsq]
    have ha : (0 : ℝ) ≤ seamCwCen0Slope d hd1 := seamCwCen0Slope_nonneg d hd1
    have hb : (0 : ℝ) ≤ recutCwHalfEnvelope d hd1 1 Cgap 0 :=
      recutCwHalfEnvelope_nonneg d hd1 zero_le_one hCgap le_rfl
    exact canonicalCutoff_of_regularity d hd cstar hcstar
      (CabsF := fun Creg => (2 * stepFourSchauderConstU d + 288 * (d : ℝ) ^ (2 : ℕ)) *
        (Creg * 729 * seamCwCen0Slope d hd1 + recutCwHalfEnvelope d hd1 1 Cgap 0) * Cbud)
      (KabsF := fun Creg M => seamKabsAt d hd1 Cgap (CcgF M)
        (Creg * 729 *
          coarseGrainingGeomFactor ((recutExponent d hd1).exponent.toReal) (homS M / 4)))
      (lt_min hg1 (by norm_num)) hCgap.le
      (fun Creg hCreg => by
        have hA0 : (0 : ℝ) ≤ Creg * 729 * seamCwCen0Slope d hd1 :=
          mul_nonneg (by linarith only [hCreg]) ha
        exact mul_nonneg (mul_nonneg (by linarith only [hU, hd2])
          (by linarith only [hA0, hb])) hCbud)
      (fun Creg hCreg M hlog =>
        seamKabsAt_nonneg d hd1 (hCcg0 M) hCgap
          (mul_nonneg (by linarith only [hCreg])
            (by linarith only [hgeom1 M hlog])))
      (fun Creg hCreg M hlog =>
        seamKabsAt_le_budget d hd1 hCgap hCreg (hCcg0 M) (hgeom1 M hlog)
          (hbud M hlog))
      hCtop
      (fun Creg hCreg =>
        seamBundleOfRegularityHalfSupGradBudget_of_supplyAt d hd hCgap
          (fun M hlog =>
            mul_nonneg (by linarith only [hCreg]) (by linarith only [hgeom1 M hlog]))
          hCcg0 hCcgDom (hsupply Creg hCreg))
  · refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro M _hcs _hgamma _m
    exact absurd M.shellPrefix.dimension hd

end

end SpontaneousStochasticity.ABKHomogenization
