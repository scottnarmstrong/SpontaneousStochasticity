module

public import SpontaneousStochasticity.Resolvent.Weak
public import SpontaneousStochasticity.Gauge.Covariance
import Homogenization.Sobolev.H1.Translation
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Ambient.BlockMatrix

/-! # Affine transport of the killed weak equation -/

public section

namespace SpontaneousStochasticity.Scale

open DivergenceFormProcess.Form Homogenization MeasureTheory
open scoped Pointwise

variable {d : ℕ} {U : Set (Vec d)}

private theorem weak_untranslate (z : Vec d) {A : CoeffField d} {g : Vec d → ℝ}
    {u : H10Function (translateSet z U)}
    (hu : IsScalarForcedWeakSolution A _ g u.toH1Function) :
    IsScalarForcedWeakSolution (fun x => A (x + z)) U (fun x => g (x + z))
      (u.untranslate z).toH1Function := by
  refine ⟨hu.1.comp_measurePreserving (measurePreserving_addRight_restrict_translateSet z U),
    fun v => ?_⟩
  have h := hu.2 (v.translate z)
  rw [← setIntegral_comp_addRight_translateSet z U, ← setIntegral_comp_addRight_translateSet z U] at h
  simpa only [H10Function.translate_toH1Function, H1Function.translate_grad,
    H1Function.translate_toFun, add_sub_cancel_right, H10Function.untranslate_toH1Function,
    H1Function.untranslate_grad] using h

private theorem weak_unscale {s : ℝ} (hs : 0 < s) {A : CoeffField d} {g : Vec d → ℝ}
    {u : H10Function (s • U)} (hu : IsScalarForcedWeakSolution A _ g u.toH1Function) :
    IsScalarForcedWeakSolution (fun x => A (s • x)) U (fun x => s ^ 2 * g (s • x))
      (u.unscale hs).toH1Function := by
  constructor
  · have hg := hu.1
    change MemLp g 2 (volume.restrict (s • U)) at hg
    apply MemLp.const_mul _ _
    apply MemLp.comp_of_map _ (measurable_const_smul s).aemeasurable
    rw [map_smul_volume_restrict hs U]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  · intro v
    have hset : s⁻¹ • (s • U) = U := by
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    let w : H10Function (s⁻¹ • (s • U)) := hset.symm ▸ v
    have hcast {V W : Set (Vec d)} (e : V = W) (v : H10Function V) (x : Vec d) :
        (e ▸ v : H10Function W).toH1Function.toFun x = v.toH1Function.toFun x ∧
        (e ▸ v : H10Function W).toH1Function.grad x = v.toH1Function.grad x := by
      subst W
      exact ⟨rfl, rfl⟩
    have hwval (x : Vec d) : w.toH1Function.toFun x = v.toH1Function.toFun x :=
      (hcast hset.symm v x).1
    have hwgrad (x : Vec d) : w.toH1Function.grad x = v.toH1Function.grad x :=
      (hcast hset.symm v x).2
    have h := hu.2 (w.unscale (inv_pos.mpr hs))
    have hchange (F : Vec d → ℝ) :
        (∫ x in U, F (s • x)) = (s ^ d)⁻¹ * ∫ x in s • U, F x := by
      simpa only [Module.finrank_fin_fun, smul_eq_mul] using
        (Measure.setIntegral_comp_smul_of_pos (μ := volume) (f := F) (s := U) hs)
    have h := congrArg (fun t : ℝ => (s ^ d)⁻¹ * t) h
    rw [← hchange, ← hchange] at h
    simp only [H10Function.unscale_toH1Function, H1Function.unscale_grad,
      H1Function.unscale_toFun, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
      hwval, hwgrad, vecDot_smul_right,
      integral_const_mul] at h
    simp only [H10Function.unscale_toH1Function, H1Function.unscale_grad, matVecMul_smul,
      vecDot_smul_left, integral_const_mul, mul_assoc]
    have he := congrArg (fun t : ℝ => s ^ 2 * t) h
    rwa [← mul_assoc, show s ^ 2 * s⁻¹ = s by field_simp] at he

private theorem weak_smul (b : ℝ) {A : CoeffField d} {g : Vec d → ℝ}
    {u : H1Function U} (hu : IsScalarForcedWeakSolution A U g u) :
    IsScalarForcedWeakSolution (fun x => b • A x) U (fun x => b * g x) u := by
  refine ⟨hu.1.const_mul b, fun v => ?_⟩
  simp only [smul_matVecMul, vecDot_smul_left, mul_assoc, integral_const_mul, hu.2 v]

/-- The inverse image cube for the affine map (y mapsto z + s y). -/
theorem openCube_eq_affine_image (z c : Vec d) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    openCube c r = translateSet z (s • openCube (s⁻¹ • (c - z)) (r / s)) := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  have hmem : x - z ∈ s • openCube (s⁻¹ • (c - z)) (r / s) ↔
      s⁻¹ • (x - z) ∈ openCube (s⁻¹ • (c - z)) (r / s) := by
    constructor
    · rintro ⟨y, hy, he⟩
      rw [← he, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      exact hy
    · intro hy
      refine ⟨_, hy, ?_⟩
      change s • (s⁻¹ • (x - z)) = x - z
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hmem]
  simp only [openCube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← div_eq_inv_mul]
  have hl (i : Fin d) : (c i - z i) / s - r / s / 2 = (c i - z i - r / 2) / s := by
    ring
  have hr (i : Fin d) : (c i - z i) / s + r / s / 2 = (c i - z i + r / 2) / s := by
    ring
  simp only [hl, hr, div_lt_div_iff_of_pos_right hs, sub_lt_sub_iff_right,
    show ∀ i : Fin d, c i - z i - r / 2 = c i - r / 2 - z i by intro i; ring,
    show ∀ i : Fin d, c i - z i + r / 2 = c i + r / 2 - z i by intro i; ring]

/-- Pullback of a zero-trace solution by the translation and triadic dilation of §7. -/
theorem killedWeak_triadic_pullback {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (l : ℤ) (c : Vec d) (r nu lam : ℝ) (f : Vec d → ℝ)
    (u : H10Function (openCube c r))
    (hu : IsScalarForcedWeakSolution (fun x => nu • (1 : Mat d) + anchoredStream hgamma j x)
      (openCube c r) (fun x => f x - lam * u.toH1Function.toFun x) u.toH1Function) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let Q' := openCube (s⁻¹ • (c - z)) (r / s)
    ∃ v : H10Function Q',
      (∀ y, v.toH1Function.toFun y = u.toH1Function.toFun (z + s • y)) ∧
      IsScalarForcedWeakSolution
        (fun y => (b * nu) • (1 : Mat d) + anchoredStream hgamma j' y) Q'
        (fun y => t * f (z + s • y) - (t * lam) * v.toH1Function.toFun y)
        v.toH1Function := by
  dsimp only
  let s : ℝ := (3 : ℝ) ^ l
  let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
  have hs : 0 < s := zpow_pos (by norm_num) _
  let Q' := openCube (s⁻¹ • (c - z)) (r / s)
  have he := openCube_eq_affine_image z c r hs
  have he' : openCube c r = translateSet z (s • Q') := he
  revert hu u
  rw [he']
  intro u hu
  let v := (u.untranslate z).unscale hs
  refine ⟨v, fun y => ?_, ?_⟩
  · simp only [v, H10Function.unscale_toH1Function, H1Function.unscale_toFun,
      H10Function.untranslate_toH1Function, H1Function.untranslate_toFun, add_comm, s]
  have hp := weak_smul b (weak_unscale hs (weak_untranslate z hu))
  have htime : b * s ^ 2 = (3 : ℝ) ^ ((2 - gamma) * (l : ℝ)) := by
    dsimp only [b, s]
    rw [← Real.rpow_intCast]
    have hpow : ((3 : ℝ) ^ (l : ℝ)) ^ (2 : ℕ) = (3 : ℝ) ^ ((l : ℝ) * 2) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact (Real.rpow_natCast _ 2).symm
    rw [hpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  obtain ⟨C, hC, htrans⟩ : ∃ C : Mat d, matTranspose C = -C ∧ ∀ x : Vec d,
      anchoredStream hgamma (Gauge.translateOmegaReg z j) x =
        anchoredStream hgamma j (x + z) - C :=
    ⟨_, Gauge.anchoredStream_translate_omegaReg hgamma j z⟩
  obtain ⟨D, hD, hdil⟩ : ∃ D : Mat d, matTranspose D = -D ∧ ∀ y : Vec d,
      anchoredStream hgamma (Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)) y =
        b • anchoredStream hgamma (Gauge.translateOmegaReg z j) (s • y) - D :=
    ⟨_, Gauge.anchoredStream_dilate_omegaReg hgamma (Gauge.translateOmegaReg z j) l⟩
  have hskew : matTranspose (b • C + D) = -(b • C + D) := by
    change (b • C + D).transpose = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, ← matTranspose, ← matTranspose, hC, hD,
      smul_neg, neg_add]
  apply (Resolvent.killedWeak_add_skew_const hskew).mp
  have hcoeff :
      (fun y => b • (nu • (1 : Mat d) + anchoredStream hgamma j (s • y + z))) =
      fun y => (b * nu) • (1 : Mat d) +
        anchoredStream hgamma (Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)) y +
        (b • C + D) := by
    funext y
    rw [hdil, htrans, smul_add, smul_smul, smul_sub]
    abel
  have hload :
      (fun y => b * (s ^ 2 * (f (s • y + z) - lam * u.toH1Function.toFun (s • y + z)))) =
      fun y => (3 : ℝ) ^ ((2 - gamma) * (l : ℝ)) * f (z + s • y) -
        ((3 : ℝ) ^ ((2 - gamma) * (l : ℝ)) * lam) * v.toH1Function.toFun y := by
    funext y
    rw [← htime]
    simp only [v, H10Function.unscale_toH1Function, H1Function.unscale_toFun,
      H10Function.untranslate_toH1Function, H1Function.untranslate_toFun,
      add_comm z (s • y)]
    ring
  rw [hcoeff, hload] at hp
  exact hp

end SpontaneousStochasticity.Scale
