module

public import SpontaneousStochasticity.PathResults.LocalizedResponse.Comparison

/-! # Homogeneity and time integration of the elliptic variation -/

public section

open SpontaneousStochasticity
open Homogenization MarkovProcess MeasureTheory Set Gauss Viscous Sharp
open scoped ENNReal NNReal Topology
noncomputable section

namespace SpontaneousStochasticity.PathResults.LocalizedResponse

variable {d : ℕ}

variable {γ l a K D V : ℝ} {ν : Ioi (0 : ℝ)} {t : ℝ≥0}
  {f g : Wave d} {hd : 2 ≤ d} {hg : 0 < γ ∧ γ ≤ 1/32}
  {G G' : Wave d → Wave d} {j : regularPair d γ}

/-- The error in the elliptic variation for an arbitrary pair of tests. -/
@[expose] def sliceError (Q : Set (Vec d)) (a : ℝ) (j : ShellSequence d)
    (G G' : Wave d → Wave d) (F H : Wave d) : ℂ :=
  (a : ℂ)^2 * (∫ x in Q, lap H x * (G (lap F) x - G' (lap F) x)) -
    2 * ∫ x in Q, H x * fderiv ℝ F x (drift j x)

private theorem scale_error (j : ShellSequence d) (Q : Set (Vec d)) (a c : ℝ)
    {F H : Wave d} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (hG : G ((c : ℂ) • lap F) = (c : ℂ) • G (lap F))
    (hG' : G' ((c : ℂ) • lap F) = (c : ℂ) • G' (lap F)) :
    sliceError Q a j G G' (c • F) (c • H) = (c : ℂ)^2 * sliceError Q a j G G' F H := by
  have e₁ : (fun x => lap (c • H) x * (G (lap (c • F)) x - G' (lap (c • F)) x)) =
      fun x => (c : ℂ)^2 * (lap H x * (G (lap F) x - G' (lap F) x)) := by
    funext x
    rw [lap_scale hF,lap_scale hH,hG,hG']
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have e₂ : (fun x => (c • H) x * fderiv ℝ (c • F) x (drift j x)) =
      fun x => (c : ℂ)^2 * (H x * fderiv ℝ F x (drift j x)) := by
    funext x
    rw [fderiv_const_smul (hF.differentiable (by simp) x)]
    simp only [Pi.smul_apply,smul_apply,Complex.real_smul]
    ring
  unfold sliceError
  rw [e₁,e₂,integral_const_mul,integral_const_mul]
  ring

private theorem undo_scale {z : ℂ} {b : ℝ} (hK : 0 < K)
    (h : ‖((K⁻¹ : ℝ) : ℂ)^2 * z‖ ≤ b) : ‖z‖ ≤ K^2*b := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h
  exact h

private theorem slice_bound (hh : dirichletHeatStmt) (hl : 0 < l) (ha : 0 < a) (hK : 0 < K)
    (hf : Test (openCube 0 l) K f) (hg' : Test (openCube 0 l) K g)
    (u : Expansion hd hg ν l a t D K ⟨j.1,j.2.1⟩ f g G)
    (v : Expansion hd hg ν l a t D K ⟨flipZero j.1,j.2.2⟩ f g G')
    (hv : ∀ F H, boundaryWave (openCube 0 l) F → boundaryWave (openCube 0 l) H →
      ‖sliceError (openCube 0 l) a j.1 G G' F H‖ ≤ V)
    (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
    let Q := openCube (0 : Vec d) l
    ‖(a : ℂ)^2 * ((∫ x in Q, greenTerm l a t G f g s x) -
        ∫ x in Q, greenTerm l a t G' f g s x) -
      2 * ∫ x in Q, killedVariation j.1 l a t f g s x‖ ≤ K^2*V := by
  intro Q
  let F := dirichletHeat 0 l a f ((t : ℝ)-s)
  let H := dirichletHeat 0 l a g s
  obtain ⟨hF,hmem,hb⟩ := heat_slice hh hd hl ha hK hf (sub_nonneg.mpr hs.2)
  obtain ⟨hH,_,hb'⟩ := heat_slice hh hd hl ha hK hg' hs.1
  have h := hv _ _ hb hb'
  rw [scale_error j.1 Q a _ hF hH (u.scale _ hmem _) (v.scale _ hmem _)] at h
  rw [← integral_sub (u.slices s hs) (v.slices s hs)]
  have he : (fun x => greenTerm l a t G f g s x - greenTerm l a t G' f g s x) =
      fun x => lap H x * (G (lap F) x - G' (lap F) x) := by
    funext x
    rw [mul_sub]
    rfl
  rw [he]
  exact undo_scale hK h

private theorem time_bound {t : ℝ} (ht : 0 < t) (b : ℂ) {U W Z : ℝ → ℂ}
    (hu : IntegrableOn U (Ioc 0 t)) (hw : IntegrableOn W (Ioc 0 t))
    (hz : IntegrableOn Z (Ioc 0 t))
    (h : ∀ s ∈ Icc 0 t, ‖b * (U s - W s) - 2 * Z s‖ ≤ V) :
    ‖b * ((∫ s in Ioc 0 t, U s) - ∫ s in Ioc 0 t, W s) -
      2 * ∫ s in Ioc 0 t, Z s‖ ≤ V * t := by
  have hi : IntegrableOn (fun s => U s - W s) (Ioc 0 t) := hu.sub hw
  rw [← integral_sub hu hw, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi.integrable.const_mul b) (hz.integrable.const_mul 2)]
  have hvol : volume.real (Ioc 0 t) = t := by
    rw [Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ht.le]
  exact (norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioc])
    (fun s hs => h s (Ioc_subset_Icc_self hs))).trans_eq (by rw [hvol])

private theorem combine {x y u v z b : ℂ} {M N : ℝ}
    (hx : ‖x - b * u‖ ≤ M) (hy : ‖y - b * v‖ ≤ M)
    (hz : ‖b*(u-v) - z‖ ≤ N) : ‖x - y - z‖ ≤ 2*M + N := by
  rw [show x - y - z = (x - b*u - (y - b*v)) + (b*(u-v) - z) by ring,two_mul]
  exact (norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add hx hy)) hz)

/-- Step 2 of Lemma 9.8. The constant-coefficient heat terms have canceled.
The two quadratic errors and the integrated elliptic error remain separate. -/
theorem paired_variation (hh : dirichletHeatStmt) (hl : 0 < l) (ha : 0 < a) (ht : 0 < t)
    (hK : 0 < K) (hf : Test (openCube 0 l) K f) (hg' : Test (openCube 0 l) K g)
    (u : Expansion hd hg ν l a t D K ⟨j.1,j.2.1⟩ f g G)
    (v : Expansion hd hg ν l a t D K ⟨flipZero j.1,j.2.2⟩ f g G')
    (hv : ∀ F H, boundaryWave (openCube 0 l) F → boundaryWave (openCube 0 l) H →
      ‖sliceError (openCube 0 l) a j.1 G G' F H‖ ≤ V) :
    let Q := openCube (0 : Vec d) l
    let B := killedVariation j.1 l a t f g
    let U := pairing l a t (livePathLawFor hd hg ⟨j.1,j.2.1⟩ ν) f g
    let W := pairing l a t (livePathLawFor hd hg ⟨flipZero j.1,j.2.2⟩ ν) f g
    (∀ s ∈ Icc 0 (t : ℝ), IntegrableOn (B s) Q) ∧
    IntegrableOn (fun s => ∫ x in Q, B s x) (Ioc 0 (t : ℝ)) ∧
    ‖(∫ x in Q, U x) - (∫ x in Q, W x) -
      2 * ∫ s in Ioc 0 (t : ℝ), ∫ x in Q, B s x‖ ≤
      2*(l^d * pairCost D K * (γ * gaussianLogScale γ ^ 9)) + K^2*V*t := by
  intro Q B U W
  obtain ⟨hB,hBt⟩ := variation_integrable hh hd hl ha hf.smooth hg'.smooth j.1 t
  exact ⟨hB,hBt,combine u.error v.error
    (time_bound ht _ u.time v.time hBt (slice_bound hh hl ha hK hf hg' u v hv))⟩

end SpontaneousStochasticity.PathResults.LocalizedResponse

end
