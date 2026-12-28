module

public import SpontaneousStochasticity.Deductions.Intervals.Probability
public import SpontaneousStochasticity.Sharp.Dyadic.Mass
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # One event for the translated Green comparisons and the two escapes -/

public section

namespace SpontaneousStochasticity.Deductions.Intervals

open Homogenization MeasureTheory MarkovProcess Set Viscous Sharp Sharp.Dyadic Gauss PathResults
open PathResults.LocalizedResponse
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

structure CubeControl (hd : 2 ≤ d) (hg : 0 < γ ∧ γ ≤ 1/32)
    (j : OmegaReg d γ) (ν : Ioi (0 : ℝ)) (z : Vec d) (l a : ℝ) (s : ℝ≥0)
    (N : ℝ) : Prop where
  green : ∃ G, greenDifference (openCube z l) ν a (anchoredStream hg j) G ∧
    greenNorm (openCube z l) G ≤ ENNReal.ofReal N
  exit : ∀ x ∈ openCube z (l/9),
    (livePathLawFor hd hg j ν x).toMeasure (survival (openCube z (l/3)) s)ᶜ ≤
      ENNReal.ofReal (γ^4)
  gaussian : Spectrum.heatLaw d (a*(s:ℝ)).toNNReal (openCube 0 (l/9))ᶜ ≤
      ENNReal.ofReal (γ^4)

/-- The single event of Step 1, with the origin included at the full
time and a nearest center available at all remaining times. -/
theorem comparison_event (diffusive : diffusiveCubesStmt) (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (g : Ioc (0 : ℝ) (1/32)) (A D : ℝ), 1 ≤ A ∧ 0 < D ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ g.1) (P : ProbabilityMeasure (ShellSequence d)),
      ShellLaw d γ cstar P →
      let hg : 0 < γ ∧ γ ≤ 1/32 := ⟨hγ.1,hγ.2.trans g.2.2⟩
      ∀ (t : ℝ≥0) (_ht : 0 < t),
        let R := inviscidSpreadingLength hg hc t
        Interfaces.Gauss.isGaussianTimeScale R 0 →
      ∀ p : ℝ, 1 ≤ p → p ≤ γ⁻¹ * (gaussianLogScale γ)⁻¹^8 →
      ∀ ν : Ioi (0:ℝ), ν.1 ≤ 1 →
        let a := R^2 / (t:ℝ)
        ∃ J : ℕ, fraction J ≤ γ ∧ (J:ℝ) ≤ 2*gaussianLogScale γ ∧
        (∀ i ≤ J, γ ≤ Real.sqrt (fraction i)) ∧
        ∃ E : Set (ShellSequence d), ∃ hE : E ⊆ OmegaReg d γ,
          MeasurableSet E ∧ ENNReal.ofReal (1-Real.exp (-p)) ≤ P.toMeasure E ∧
          ∀ j, ∀ hj : j ∈ E,
            ∀ i : Fin (J+1), ∀ k : Grid d γ,
              let n := scaleIndex γ A R i
              CubeControl hd hg ⟨j,hE hj⟩ ν (gridCenter n k) ((3:ℝ)^n) a
                (remaining t i) (D * Sharp.Dyadic.weight γ (p+gaussianLogScale γ) *
                  gaussianLogScale γ * (remaining t i : ℝ)) := by
  obtain ⟨g₀,ep,A,C,b,B,hA,hC,hb,hB,H⟩ := diffusive d hd cstar hc
  let u := 48 * ep.delta.1 ^ (-2 : ℤ)
  have hu : 0 < u := by have := ep.delta.2.1; unfold u; positivity
  obtain ⟨g,hg⟩ := admissible_orders d hB hb hu g₀
  let D := C*(Real.exp 1*amp d B+1)
  have hD : 0 < D := by
    have := amp_pos d hB
    unfold D
    positivity
  refine ⟨g,A,D,hA,hD,?_⟩
  intro γ hγ P hP hg' t ht R hm p hp hsmall ν hν a
  obtain ⟨hγ₀,horders⟩ := hg γ hγ.1 hγ.2
  obtain ⟨hq,hqe⟩ := horders p hp hsmall
  obtain ⟨_,htail,hcube⟩ := H γ ⟨hγ.1,hγ₀⟩ P hP
  obtain ⟨J,hJ,hJl,htimes⟩ := schedule hg'
  have hR : 0 < R := zero_lt_one.trans_le (by simpa only [zpow_zero] using hm.1)
  have ht' : 0 < (t:ℝ) := ht
  have ha : 0 < a := by unfold a; positivity
  have he : a*(t:ℝ) = R^2 := div_mul_cancel₀ _ ht'.ne'
  let q := order d γ p
  let ℓ := gaussianLogScale γ
  have hl := gaussianLogScale_pos γ
  have hrate : Real.sqrt γ * ℓ ≤ Sharp.Dyadic.weight γ (p+ℓ) := by
    unfold Sharp.Dyadic.weight
    have hℓ := gaussianLogScale_ge_one γ
    have h := Real.one_le_sqrt.mpr (show 1 ≤ p+ℓ by linarith)
    have hℓ3 : ℓ ≤ ℓ^3 := by
      simpa using pow_le_pow_right₀ hℓ (show 1 ≤ 3 by decide)
    exact (mul_le_mul_of_nonneg_left hℓ3 (Real.sqrt_nonneg γ)).trans
      (le_mul_of_one_le_right (by positivity) h)
  let F (i : Fin (J+1) × Grid d γ) (j : ShellSequence d) := ∀ hj : j ∈ OmegaReg d γ,
    let n := scaleIndex γ A R i.1
    CubeControl hd hg' ⟨j,hj⟩ ν (gridCenter n i.2) ((3:ℝ)^n) a
      (remaining t i.1) (D*Sharp.Dyadic.weight γ (p+ℓ)*ℓ*(remaining t i.1 : ℝ))
  have hpair (i : Fin (J+1) × Grid d γ) :
      Likely P (Real.exp (-q)+Real.exp (-q)) (F i) := by
    let n := scaleIndex γ A R i.1
    let l := (3:ℝ)^n
    let z := gridCenter n i.2
    let s := remaining t i.1
    obtain ⟨Ev,hEv,hG,hT⟩ := hcube ν hν n
    have hside := scale_side (γ := γ) hA hR ht he i.1
    have ⟨hslo,_,hshi⟩ := htimes i.1 (Nat.le_of_lt_succ i.1.isLt)
    have hlow : γ*(t:ℝ)/2 ≤ (s:ℝ) := by
      unfold s
      rw [remaining_coe]
      nlinarith only [mul_le_mul_of_nonneg_right hslo.le ht'.le]
    have hhigh : s ≤ t := by
      change (s:ℝ) ≤ (t:ℝ)
      unfold s
      rw [remaining_coe]
      exact mul_le_of_le_one_left ht'.le hshi
    obtain ⟨_,hx,hs,hgreen⟩ := hT t ht hm s hlow hhigh hside
    have el : (3:ℝ)^(n-2) = l/9 := by unfold l; rw [zpow_sub₀ (by norm_num)]; norm_num
    have em : (3:ℝ)^(n-1) = l/3 := by unfold l; rw [zpow_sub₀ (by norm_num)]; norm_num
    have hthreshold : Likely P (Real.exp (-q)) (fun j => PathResults.threshold hP ep ν (n-1) z j ≤ ENNReal.ofReal u) := by
      apply likely_of_bad
      simp only [not_le]
      exact (htail ν (n-1) z u le_rfl).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hqe)))
    have hamplitude := ((amplitude_tail hγ.1 hB hp hq hEv).pull (hG z false).1).with_ae
      (hgreen z false)
    apply (hthreshold.and hamplitude (by positivity) (by positivity)).imp
    rintro j ⟨hthr,hamp,hj,G,hG',hgn⟩ hj'
    refine ⟨⟨G,hG',hgn.trans (ENNReal.ofReal_le_ofReal ?_)⟩, ?_, ?_⟩
    · calc
        _ ≤ C*(Real.exp 1*amp d B*Sharp.Dyadic.weight γ (p+ℓ) + Sharp.Dyadic.weight γ (p+ℓ))*ℓ*(s:ℝ) := by gcongr
        _ = _ := by unfold D; ring
    · intro x hx'
      have h := hx z ⟨j,hj'⟩ hthr false
      rw [el,em] at h
      change (livePathLawFor hd hg' ⟨j,hj'⟩ ν x).toMeasure
        (survival (openCube z (l/3)) s)ᶜ ≤ _
      have hset : (survival (openCube z (l/3)) s)ᶜ =
          {w | ContinuousPath.exitTime (openCube z (l/3)) w ≤ (s:ℝ≥0∞)} := by
        ext w
        simp [survival, ENNReal.ofReal_coe_nnreal]
      rw [hset]
      simpa only [Bool.false_eq_true, ite_false] using h x hx'
    · have hσ : 0 < (a*(s:ℝ)).toNNReal := Real.toNNReal_pos.mpr
        (mul_pos ha (remaining_pos ht _))
      change Spectrum.heatLaw d (a*(s:ℝ)).toNNReal (openCube 0 (l/9))ᶜ ≤ _
      rw [← el]
      apply hs _ hσ
      change ((a*(s:ℝ)).toNNReal : ℝ) ≤ 2*a*(s:ℝ)
      rw [Real.coe_toNNReal _ (by positivity)]
      calc
        a*(s:ℝ) ≤ 2*(a*(s:ℝ)) := le_mul_of_one_le_left (mul_nonneg ha.le s.2) (by norm_num)
        _ = _ := by ring
  obtain ⟨E,hmE,hprob,hgood⟩ := likely_all (by positivity) hpair
  let E' := E ∩ OmegaReg d γ
  have hmE' : MeasurableSet E' := hmE.inter (Model.omegaReg_measurableSet γ)
  have hprob' : P.toMeasure E'ᶜ ≤ ENNReal.ofReal (Real.exp (-p)) := by
    have hz : P.toMeasure (OmegaReg d γ)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (Model.omegaReg_measurableSet γ),
        Model.omegaReg_measure_eq_one P hP, tsub_self]
    rw [show E'ᶜ = Eᶜ ∪ (OmegaReg d γ)ᶜ from compl_inter E (OmegaReg d γ)]
    exact (measure_union_le _ _).trans ((add_le_add hprob hz.le).trans (by
      rw [add_zero]
      exact ENNReal.ofReal_le_ofReal (grid_probability hg' hJl p)))
  refine ⟨J,hJ,hJl,fun i hi => (htimes i hi).2.1,E',inter_subset_right,hmE',?_,fun j hj i k => hgood j hj.1 (i,k) hj.2⟩
  rw [ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
  have he := (prob_compl_eq_one_sub (μ := P.toMeasure) hmE'.compl).symm
  rw [compl_compl] at he
  exact (tsub_le_tsub_left hprob' 1).trans_eq he

end

end SpontaneousStochasticity.Deductions.Intervals
