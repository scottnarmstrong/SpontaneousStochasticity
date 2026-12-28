module

public import SpontaneousStochasticity.UniformRates.Interfaces.Averages
import SpontaneousStochasticity.Strongrate.DepthMoment
import SpontaneousStochasticity.Strongrate.NewtonLoad
import SpontaneousStochasticity.Strongrate.ResolventLoad
import SpontaneousStochasticity.ABKHomogenization.Size
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The common half-Hölder bound on the closed side-three cube -/

public section

namespace SpontaneousStochasticity.UniformRates

namespace Dyadic

open Strongrate

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Filter
open Resolvent CutoffRegularity Holdercut Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form ZeroTraceSobolev WithLp
open scoped ENNReal

private theorem rep_bounds {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (nu lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z 3))
    (u : H10Function (openCube z 3))
    (hu : ofH10Function u = killedResolvent hg j z 3 nu.property lam.property.le f.1)
    (v : Vec d → ℝ) (hv : ContinuousOn v (closure (openCube z 3)))
    (hv0 : ∀ x ∈ closure (openCube z 3) \ openCube z 3, v x = 0)
    (hvae : v =ᵐ[volume.restrict (openCube z 3)] u.toH1Function.toFun)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hub : ∀ᵐ x ∂volume.restrict (openCube z 3), |u.toH1Function.toFun x| ≤ A)
    (hhold : ∀ x ∈ closure (openCube z 3), ∀ y ∈ closure (openCube z 3),
      |v x - v y| ≤ D * euclideanDist x y ^ (1 / 2 : ℝ)) :
    let Q := openCube z 3
    let V := killedResolventRep hd hg j z zero_lt_three nu.property lam.property.le f.1 f.2
    (⨆ x : closure Q, ENNReal.ofReal |V x|) +
        Pairing.pairingHolderSeminormOn (closure Q) (1 / 2) (Pairing.pairingClosedMapExtension V) ≤
      ENNReal.ofReal (A + D) := by
  intro Q V
  have hQ : IsOpen Q := (killed_openCube_domain z 3).isOpen
  let W : C(closure Q, ℝ) := ⟨_, hv.domRestrict⟩
  have hWV : W = V := by
    apply (killedResolventRep_spec hd hg j z zero_lt_three nu.property lam.property.le f.1 f.2 W).1
    refine ⟨fun x hx => hv0 x ⟨x.property, hx⟩, ?_⟩
    rw [← hu, toL2_ofH10Function]
    filter_upwards [hvae, u.toH1Function.coeFn_toScalarL2] with x hx hux hxQ
    exact hux.trans hx.symm
  have hvb : ∀ x ∈ closure Q, |v x| ≤ A := by
    have hc : ContinuousOn (fun x => min |v x| A) Q := (continuous_min.comp_continuousOn ((hv.mono subset_closure).abs.prodMk continuousOn_const))
    have hae : (fun x => min |v x| A) =ᵐ[volume.restrict Q] fun x => |v x| := by
      filter_upwards [hvae, hub] with x hx h
      rw [hx, min_eq_left h]
    have hclip := Measure.eqOn_open_of_ae_eq hae hQ hc (hv.mono subset_closure).abs
    intro x hx
    by_cases h : x ∈ Q
    · exact min_eq_left_iff.mp (hclip h)
    · rw [hv0 x ⟨hx, h⟩, abs_zero]
      exact hA
  rw [← hWV, ENNReal.ofReal_add hA hD]
  apply add_le_add
  · exact iSup_le fun x => ENNReal.ofReal_le_ofReal (hvb x x.property)
  · unfold Pairing.pairingHolderSeminormOn
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
      iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
    have hdist : 0 < euclideanDist x y := by
      rw [euclideanDist]
      exact lt_of_le_of_ne (euclideanNorm_nonneg _) (Ne.symm (fun hzero =>
        hxy (sub_eq_zero.mp (euclideanNorm_eq_zero_iff.mp hzero))))
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hdist _)).mpr
    change ‖Pairing.pairingClosedMapExtension W x - Pairing.pairingClosedMapExtension W y‖ ≤ _
    rw [Pairing.pairingClosedMapExtension, Pairing.pairingClosedMapExtension,
      dite_eq_left hx, dite_eq_left hy, Real.norm_eq_abs]
    exact hhold x hx y hy

private theorem sigma_lower {s cstar gamma : ℝ} (hc : 0 < cstar)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (hs : 1 / 2 * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (1 : ℤ)) ≤ s) :
    Real.sqrt cstar / 2 ≤ s := by
  have hbase : Real.sqrt cstar ≤ Real.sqrt (cstar / gamma) := by
    apply Real.sqrt_le_sqrt
    exact (le_div_iff₀ hg).2 (mul_le_of_le_one_right hc.le hg1)
  have he : (1 : ℝ) ≤ (3 : ℝ) ^ (gamma * (1 : ℤ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  calc
    Real.sqrt cstar / 2 = 1 / 2 * Real.sqrt cstar := by ring
    _ ≤ 1 / 2 * Real.sqrt (cstar / gamma) :=
      mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) he).trans hs

private theorem holder_scale {C F L A t u r : ℝ} {n : ℕ} (hC : 0 ≤ C)
    (ht : t ≤ F * (1 + L) * A) (hr : 0 ≤ r)
    (hu : (3 : ℝ) ^ ((1 / 2 : ℝ) * ((1 : ℤ) : ℝ)) * |u| ≤
      C * (3 : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (n : ℝ) / 2) * t * r ^ (1 / 2 : ℝ)) :
    |u| ≤ C * F * (1 + L) * (3 : ℝ) ^ ((n : ℝ) / 4) * A * r ^ (1 / 2 : ℝ) := by
  rw [Int.cast_one, mul_one, show (1 - (1 / 2 : ℝ)) * (n : ℝ) / 2 = (n : ℝ) / 4 by ring] at hu
  refine (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (by norm_num) (by norm_num))).trans
    (hu.trans ?_)
  calc
    _ ≤ C * (3 : ℝ) ^ ((n : ℝ) / 4) * (F * (1 + L) * A) * r ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
    _ = _ := by ring

end Dyadic

open SpontaneousStochasticity.UniformRates.Dyadic Strongrate Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open Resolvent CutoffRegularity Holdercut Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form ZeroTraceSobolev WithLp
open scoped ENNReal

/-- Lemma 7.2. The same depth controls both signs for all discounts and
bounded loads, and has a uniform exponential moment at each viscosity. -/
theorem holderMoments : holderMomentsStmt := by
  intro d cstar hd hcstar
  let : NeZero d := ⟨by omega⟩
  let h := cutoff_regularity d cstar hcstar
  let Creg := h.choose_spec.choose_spec.choose
  obtain ⟨gammaR, _, _, hCr, hgR, hRcap, hRprod, hregular⟩ :=
    h.choose_spec.choose_spec.choose_spec
  obtain ⟨M, hM, hmoment⟩ := strongrate_depth_moment d hd Creg hCr
  obtain ⟨gammaS, hgS, hScap, hsize⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hcstar
  obtain ⟨CN, hCN, hnewton⟩ := strongrate_newton_load d hd
  let K := 32 * (d : ℝ) * Creg * Real.log 3
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hCrpos : 0 < Creg := zero_lt_one.trans_le hCr
  have hK : 0 < K := by dsimp [K]; positivity
  let gamma0 := min gammaR (min gammaS K⁻¹)
  have hg0 : 0 < gamma0 := lt_min hgR (lt_min hgS (inv_pos.mpr hK))
  have hg0R : gamma0 ≤ gammaR := min_le_left _ _
  have hg0S : gamma0 ≤ gammaS := (min_le_right _ _).trans (min_le_left _ _)
  have hg0K : gamma0 ≤ K⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall0 : 32 * d * Creg * gamma0 * Real.log 3 ≤ 1 := by
    calc
      _ = K * gamma0 := by dsimp [K]; ring
      _ ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left hg0K hK.le
      _ = 1 := mul_inv_cancel₀ hK.ne'
  let s0 := Real.sqrt cstar / 2
  have hs0 : 0 < s0 := half_pos (Real.sqrt_pos.mpr hcstar)
  let C := 1 + Creg * (1 + s0⁻¹ * (3 : ℝ) ^ (3 / 2 : ℝ) * (2 * CN))
  refine ⟨max C M, gamma0, hM.trans_le (le_max_right _ _), hg0, hg0R.trans hRcap, ?_⟩
  intro gamma hg hsmall P hP nu X Q
  have hgR' := hsmall.trans hg0R
  have hprod := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgR') hCrpos.le).trans hRprod
  have ha : (1 / 2 : ℝ) ≤ 1 - Creg * Real.sqrt gamma := by linarith only [hprod]
  obtain ⟨_, _, hX, _, ht, hreg⟩ :=
    hregular hP hgR' 1 (0 : Vec d) nu (1 / 2) (by norm_num) ha
  have hs := (hsize gamma hg (hsmall.trans hg0S) P hP 1 nu).2.2.1
  have hslo : s0 ≤ (effectiveDiffusivity P hP 1 nu : ℝ) :=
    sigma_lower hcstar hg ((hsmall.trans hg0S).trans (hScap.trans (by norm_num))) hs
  have hsmall' : 32 * d * Creg * gamma * Real.log 3 ≤ 1 :=
    le_trans (by gcongr) hsmall0
  refine ⟨hX, (hmoment P.toMeasure X hX gamma hg hsmall' ht).trans
    (ENNReal.ofReal_le_ofReal (le_max_right _ _)), ?_⟩
  filter_upwards [hreg] with j hj
  obtain ⟨_, hj, hreg⟩ := hj
  refine ⟨hj, ?_⟩
  intro adjoint lam f j' v
  let z : Vec d := 0
  let hgam : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg, hgR'.trans hRcap⟩
  let A := (eLpNorm f.1 ∞ (volume.restrict Q)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hQ := killed_openCube_domain z 3
  obtain ⟨u, hclass, hweak, hsup, hb, hbSize⟩ := strongrate_resolvent_residual hgam j' z 3 nu lam f
  let b := fun x => f.1 x - (lam : ℝ) * u.toH1Function.toFun x
  let g := fun x => ofLp (Newton.newtonField z 3 b x)
  obtain ⟨hG, hdiv⟩ := hnewton b hb
  have hgfin : holdercutDataSeminorm Q g < ⊤ := hG.trans_lt ENNReal.ofReal_lt_top
  have hgSize : (holdercutDataSeminorm Q g).toReal ≤ 2 * CN * A := by
    calc
      _ ≤ CN * lpNorm b ∞ (volume.restrict Q) :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hCN.le lpNorm_nonneg))
      _ ≤ CN * (2 * A) := mul_le_mul_of_nonneg_left hbSize hCN.le
      _ = _ := by ring
  have hcoeff (x : Vec d) : anchoredStream hgam j' x =
      (if !adjoint then (1 : ℝ) else -1) • anchoredStream hgam ⟨j, hj⟩ x := by
    cases adjoint <;> simp [j', killed_anchoredStream_negate]
  have hw : IsDivFormWeakSolutionOn
      (fun x => (nu : ℝ) • (1 : Mat d) + (if !adjoint then (1 : ℝ) else -1) •
        anchoredStream hgam ⟨j, hj⟩ x) Q u.toH1Function g := by
    apply isDivFormWeakSolutionOn_def.2
    intro phi
    simp_rw [← hcoeff]
    rw [hweak.2 phi, hdiv phi, neg_neg]
  have hscale : (3 : ℝ) ^ (1 : ℤ) = 3 := zpow_one _
  have hR := hreg (!adjoint) none (by simp)
  dsimp only [Option.elim] at hR
  rw [hscale] at hR
  obtain ⟨w, hwAE, hwcont, hw0, hwH⟩ := (hR g hgfin
    u.toH1Function hw (closure Q) (Or.inr ⟨rfl, u, rfl⟩)).1
  have hvol : volume Q = ENNReal.ofReal ((3 : ℝ) ^ d) :=
    Classical.volume_openCube_side z zero_lt_three
  have hosc := strongrate_oscillation_le hQ.isOpen.measurableSet
    (hvol ▸ ENNReal.ofReal_pos.mpr (by positivity : 0 < (3 : ℝ) ^ d))
    (hvol.trans_ne ENNReal.ofReal_ne_top) u.toH1Function.memL2
    (mul_nonneg (inv_nonneg.mpr lam.property.le) hA) hsup
  let s := (effectiveDiffusivity P hP 1 nu : ℝ)
  let D := (3 : ℝ) ^ (3 / 2 : ℝ)
  let Z := (3 : ℝ) ^ ((X j : ℝ) / 4)
  have hZ : 1 ≤ Z := Real.one_le_rpow (by norm_num) (by positivity)
  have hsInv : s⁻¹ ≤ s0⁻¹ := inv_anti₀ hs0 hslo
  let L := (lam : ℝ)⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr lam.property.le
  let B := Creg * (1 + s0⁻¹ * D * (2 * CN))
  have hB : 0 ≤ B := by dsimp [B, D]; positivity
  have hdatum : holdercutEstimateDatum 1 z s u.toH1Function.toFun g ≤
      (1 + s0⁻¹ * D * (2 * CN)) * (1 + L) * A := by
    rw [holdercutEstimateDatum]
    simp only [hscale, Int.cast_one, mul_one]
    have hforcing := mul_le_mul (mul_le_mul_of_nonneg_right hsInv (by positivity : 0 ≤ D)) hgSize
      ENNReal.toReal_nonneg (by positivity : 0 ≤ s0⁻¹ * D)
    change Classical.normalizedCubeOscillation Q u.toH1Function.toFun +
      s⁻¹ * D * (holdercutDataSeminorm Q g).toReal ≤ _
    refine (add_le_add hosc hforcing).trans ?_
    have hnon : 0 ≤ s0⁻¹ * D * (2 * CN) := by positivity
    change L * A + s0⁻¹ * D * (2 * CN * A) ≤ _
    nlinarith only [mul_nonneg hnon hL, mul_nonneg (mul_nonneg hnon hL) hA, hA]
  have hwH' (x : Vec d) (hx : x ∈ closure Q) (y : Vec d) (hy : y ∈ closure Q) :
      |w x - w y| ≤ B * (1 + L) * Z * A * euclideanDist x y ^ (1 / 2 : ℝ) :=
    holder_scale hCrpos.le hdatum (euclideanDist_nonneg x y) (hwH x hx y hy)
  have hwAE' : w =ᵐ[volume.restrict Q] u.toH1Function.toFun := by
    rwa [Set.inter_eq_right.mpr subset_closure] at hwAE
  have hH := rep_bounds hd hgam j' z nu lam f u hclass w hwcont (hw0 rfl)
    hwAE' (by positivity : 0 ≤ L * A) (by positivity : 0 ≤ B * (1 + L) * Z * A) hsup hwH'
  refine hH.trans (le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (show C * (1 + L) * Z ≤ max C M * (1 + L) * Z by gcongr; exact le_max_left _ _)) _))
  rw [← ENNReal.ofReal_toReal f.2.eLpNorm_ne_top, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change L * A + B * (1 + L) * Z * A ≤ C * (1 + L) * Z * A
  have hLZ : L ≤ (1 + L) * Z := (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) hZ)
  calc
    _ ≤ (1 + L) * Z * A + B * (1 + L) * Z * A :=
      add_le_add_left (mul_le_mul_of_nonneg_right hLZ hA) _
    _ = _ := by change _ = (1 + B) * (1 + L) * Z * A; ring

end SpontaneousStochasticity.UniformRates
