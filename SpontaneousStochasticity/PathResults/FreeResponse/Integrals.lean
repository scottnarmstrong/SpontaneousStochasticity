module

public import SpontaneousStochasticity.PathResults.FreeResponse.Kernel
public import SpontaneousStochasticity.PathResults.FreeResponse.Product
import SpontaneousStochasticity.Sharp.Green.Duality

/-! # Integration of the interior estimate and control of the exterior -/

public section

namespace SpontaneousStochasticity.PathResults.FreeResponse

open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {γ : ℝ}

variable {n R l C t : ℝ} {χ : Vec d → ℝ} {i : Fin d} {j : ShellSequence d}

abbrev inside (d : ℕ) (l : ℝ) : Set (Cylinder d) :=
  univ ×ˢ (openCube (0 : Vec d) l ×ˢ univ)

theorem ae_time (t : ℝ) : ∀ᵐ s ∂volume.restrict (Ioc 0 t), s ∈ Ioo 0 t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem exterior_base (hR : 0 < R) (ht : 0 < t) (hl : 0 < l)
    (htail : SmallTail d R l γ) :
    (∫ p in (inside d l)ᶜ, base R t p ∂cyl d t) ≤ 2*γ^4*t := by
  let S := {p : Pair d | p.1 ∉ openCube 0 l}
  have he : (cyl d t).restrict (inside d l)ᶜ =
      (volume.restrict (Ioc 0 t)).prod ((pairVol d).restrict S) := by
    have hh : (inside d l)ᶜ = univ ×ˢ S := by ext; simp [inside, S]
    rw [hh, cyl, ← Measure.prod_restrict, Measure.restrict_univ]
  have hi := (base_mass d hR ht).1.restrict (s := (inside d l)ᶜ)
  rw [he] at hi ⊢
  rw [integral_prod _ hi]
  apply (integral_mono_ae hi.integral_prod_left (integrable_const (2*γ^4)) _).trans_eq
  · rw [setIntegral_const, time_mass ht, smul_eq_mul, mul_comm]
  filter_upwards [ae_time t] with s hs
  obtain ⟨ha,hb,_⟩ := slice_times hR ht hs
  dsimp only [base]
  rw [mul_comm s]
  exact exterior_mass hR hl htail (mul_pos ha hs.1) hb

theorem first_eq (hv : variationIntegrable i n R t j) :
    firstVariation i n R t j = pref n R * (∫ p, kernel i n R t j p ∂cyl d t) := by
  have hi : Integrable (kernel i n R t j) (cyl d t) := hv.1
  rw [integral_prod _ hi, firstVariation]
  refine congrArg (pref n R * ·) (integral_congr_ae ?_)
  filter_upwards [hi.prod_right_ae] with s hs
  exact (integral_prod _ hs).symm

/-- A common estimate for the exceptional samples and the exterior
of the comparison cube. -/
theorem region_bound (hR : 0 < R) (ht : 0 < t) (hg : 0 < γ)
    (hn : n ∈ ({1, 2} : Set ℝ)) (hR' : 1 ≤ R)
    (hj : Integrable (energy i R t j) (cyl d t)) (S : Set (Cylinder d))
    {m : ℝ} (hm : (∫ p in S, base R t p ∂cyl d t) ≤ m) :
    ‖pref n R * (∫ p in S, kernel i n R t j p ∂cyl d t)‖ ≤
      4 * (γ * cost i R t j + γ⁻¹ * m) := by
  rw [norm_mul]
  apply mul_le_mul (pref_bound hn hR') _ (norm_nonneg _) (by norm_num)
  have he : (∫ p in S, energy i R t j p ∂cyl d t) ≤ cost i R t j :=
    setIntegral_le_integral hj (ae_of_all _ fun _ => mul_nonneg (weight_pos ..) (sq_nonneg _))
  have hi := (hj.const_mul γ).add ((base_mass d hR ht).1.const_mul γ⁻¹)
  apply (norm_integral_le_of_norm_le hi.restrict _).trans
  · simp only [Pi.add_apply]
    rw [integral_add (hj.const_mul γ).restrict ((base_mass d hR ht).1.const_mul γ⁻¹).restrict,
      integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left he hg.le)
      (mul_le_mul_of_nonneg_left hm (by positivity))
  · apply ae_restrict_of_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := pairVol d)).ae
      (ae_time t)] with p hp
    exact kernel_bound i n ht hg j p hp.2.le

theorem variation_bound (ht : 0 < t) (hg : 0 < γ) (hn : n ∈ ({1, 2} : Set ℝ))
    (hR : 1 ≤ R) (hj : Integrable (energy i R t j) (cyl d t)) :
    ‖firstVariation i n R t j‖ ≤ 4 * (γ * cost i R t j + γ⁻¹ * t) := by
  have hr := zero_lt_one.trans_le hR
  rw [first_eq (integrable_variation n hr ht hj)]
  simpa only [Measure.restrict_univ] using region_bound hr ht hg hn hR hj univ
    (m := t) (by rw [Measure.restrict_univ, (base_mass d hr ht).2])

@[expose] def localError (d : ℕ) (l C γ t : ℝ) :=
  factor d C * γ^4 * (C * Real.sqrt (gaussianLogScale γ)) * l^d * t

abbrev term (j : ShellSequence d) (i : Fin d) (n R l t : ℝ) (χ : Vec d → ℝ) :=
  killedVariation j l (R^2/t) t (forward i n R χ) (backward i n R χ)

private theorem inner_bound (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (ht : 0 < t)
    (hv : variationIntegrable i n R t j)
    (hvel : ∀ x ∈ openCube 0 l, euclideanNorm (drift j x) ≤ C * Real.sqrt (gaussianLogScale γ))
    (hb : ∀ s ∈ Icc 0 t, IntegrableOn (term j i n R l t χ s) (openCube 0 l))
    (hi : IntegrableOn (fun s => ∫ x in openCube 0 l, term j i n R l t χ s x) (Ioc 0 t)) :
    ‖2 * (∫ s in Ioc 0 t, ∫ x in openCube 0 l, term j i n R l t χ s x) -
      pref n R * (∫ p in inside d l, kernel i n R t j p ∂cyl d t)‖ ≤ localError d l C γ t := by
  have hk : Integrable (kernel i n R t j) (cyl d t) := hv.1
  have h := hk.restrict (s := inside d l)
  have he : (cyl d t).restrict (inside d l) =
      (volume.restrict (Ioc 0 t)).prod ((volume.restrict (openCube 0 l)).prod volume) := by
    rw [inside, cyl, pairVol, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_univ, Measure.restrict_univ]
  rw [he] at h ⊢
  rw [integral_prod _ h, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi.const_mul _) (h.integral_prod_left.const_mul _), localError]
  apply (norm_setIntegral_le_of_norm_le_const_ae (C :=
    factor d C * γ^4 * (C * Real.sqrt (gaussianLogScale γ)) * l^d)
    (measure_Ioc_lt_top (μ := volume) (a := 0) (b := t)) _).trans_eq
  · rw [time_mass ht]
  filter_upwards [ae_time t, h.prod_right_ae] with s hs hk'
  rw [integral_prod _ hk', ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hb s (Ioo_subset_Icc_self hs)).const_mul _) (hk'.integral_prod_left.const_mul _)]
  have hf := Green.finite_cube (0 : Vec d) l
  have hq : volume (openCube (0 : Vec d) l) < ⊤ := by
    rw [← Measure.restrict_apply_univ]
    exact measure_lt_top _ _
  apply (norm_setIntegral_le_of_norm_le_const hq (fun x hx =>
    pointwise heat w i ht hs j x hx (hvel x hx))).trans_eq
  rw [Green.cube_size _ w.hl]

/-- Removing the boundary costs the integrated pointwise error plus
the exterior contribution controlled by the Gaussian tail. -/
theorem remove_boundary (heat : dirichletHeatStmt)
    (w : Window d n R l γ C χ) (ht : 0 < t) (hg : 0 < γ)
    (hj : Integrable (energy i R t j) (cyl d t))
    (hvel : ∀ x ∈ openCube 0 l, euclideanNorm (drift j x) ≤ C * Real.sqrt (gaussianLogScale γ))
    (hb : ∀ s ∈ Icc 0 t, IntegrableOn (term j i n R l t χ s) (openCube 0 l))
    (hi : IntegrableOn (fun s => ∫ x in openCube 0 l, term j i n R l t χ s x) (Ioc 0 t)) :
    ‖2 * (∫ s in Ioc 0 t, ∫ x in openCube 0 l, term j i n R l t χ s x) -
      firstVariation i n R t j‖ ≤ localError d l C γ t +
        4 * (γ * cost i R t j + γ⁻¹ * (2*γ^4*t)) := by
  have hv := integrable_variation n w.hR ht hj
  have hk : Integrable (kernel i n R t j) (cyl d t) := hv.1
  have hm : MeasurableSet (inside d l) :=
    MeasurableSet.univ.prod ((cube_meas w.hl).prod MeasurableSet.univ)
  rw [first_eq hv, ← integral_add_compl hm hk, mul_add, ← sub_sub]
  exact (norm_sub_le ..).trans (add_le_add (inner_bound heat w ht hv hvel hb hi)
    (region_bound w.hR ht hg w.freq w.rad.1 hj _ (exterior_base w.hR ht w.hl w.tail)))

end

end SpontaneousStochasticity.PathResults.FreeResponse
