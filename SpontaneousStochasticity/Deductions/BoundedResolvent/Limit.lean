module

public import SpontaneousStochasticity.Deductions.BoundedResolvent.Local
public import SpontaneousStochasticity.Deductions.BoundedResolvent.Interior
import SpontaneousStochasticity.Deductions.BoundedResolvent.Depth
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The uniform local estimate along bounded-depth subsequences -/

public section

namespace SpontaneousStochasticity.Deductions.BoundedResolvent

open Homogenization MeasureTheory Filter Set TopologicalSpace CurrentResults Yaglom Cellprob
open scoped ENNReal Topology

/-- On every interior rational cube, the bounded-depth dyadic subsequence
transfers the viscous Hölder estimate to the strong unit-resolvent limit. -/
theorem bounded_unit_holder {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ : ℝ}
    (hg : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ) (C α : ℝ)
    (hC : 0 ≤ C) (hα : 0 < α) (hα₁ : α ≤ 1)
    (X : (Fin d → ℚ) → ℤ → ℕ → ℕ) (s : ℤ → ℕ → ℝ)
    (hDepth : ∀ q m, ∃ N : ℕ, ∃ I : ℕ → ℕ, StrictMono I ∧ ∀ i, X q m (I i) ≤ N)
    (hEst : ∀ q m i, InteriorEstimate (anchoredStream hg k) (fun l => (q l : ℝ)) m
      (cellDyadicViscosity i).1 α C (X q m i) (s m i))
    (hs : ∀ m, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ i, s₀ ≤ s m i)
    (G : Opens (Vec d)) (u f : ScalarL2 (G : Set (Vec d)))
    (D : ℝ) (hD : 0 ≤ D) (hf : ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |f x| ≤ D)
    (w : PosReal → H1Function (G : Set (Vec d)))
    (hw : ∀ ν, UnitSolution (anchoredStream hg k) G f ν (w ν))
    (hwb : ∀ ν, ∀ᵐ x ∂volume.restrict (G : Set (Vec d)), |(w ν).toFun x| ≤ D)
    (hlim : Tendsto (fun ν => (w ν).toScalarL2) rightZero (𝓝 u)) :
    ∀ a ∈ Ioc (0 : ℝ) α, LocalHolder a G (⇑u) := by
  let center (q : Fin d → ℚ) : Vec d := fun l => (q l : ℝ)
  let ι := {p : (Fin d → ℚ) × ℤ // closure (openCube (center p.1) ((3 : ℝ) ^ p.2)) ⊆ (G : Set (Vec d))}
  let V (p : ι) := openCube (center p.1.1) ((3 : ℝ) ^ (p.1.2 - 1))
  have hV (p : ι) : IsOpen (V p) := (Resolvent.killed_openCube_domain _ _).isOpen
  have hVQ (p : ι) : V p ⊆ openCube (center p.1.1) ((3 : ℝ) ^ p.1.2) := by
    dsimp [V]
    rw [Classical.openCube_eq_supBall _ (by positivity), Classical.openCube_eq_supBall _ (by positivity)]
    apply Metric.ball_subset_ball
    exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num)
  have hcover : (⋃ p : ι, V p) = (G : Set (Vec d)) := by
    apply Subset.antisymm
    · exact iUnion_subset fun p => (hVQ p).trans (subset_closure.trans p.2)
    · intro x hx
      obtain ⟨q, m, hxV, hQ⟩ := exists_rational_cube G.isOpen hx
      exact mem_iUnion.mpr ⟨⟨(q, m), hQ⟩, hxV⟩
  apply patch_holder V hV hcover u hα
  intro p
  let q := p.1.1
  let m := p.1.2
  obtain ⟨N, I, hI, hbound⟩ := hDepth q m
  obtain ⟨s₀, hs₀, hslow⟩ := hs m
  obtain ⟨H, hH, hEstH⟩ := uniform_interior_holder hd hg k (center q) m D C α s₀ hD hC hα₁ hs₀ N
  have hsub : openCube (center q) ((3 : ℝ) ^ m) ⊆ (G : Set (Vec d)) := subset_closure.trans p.2
  have hevery (i : ℕ) := hEstH G hsub f (cellDyadicViscosity (I i)) (w (cellDyadicViscosity (I i)))
    (X q m (I i)) (s m (I i)) (hbound i) (hslow (I i)) (hEst q m (I i))
    (hw _) hf (hwb _)
  choose v hv hvc hvH using hevery
  have ht := hlim.comp (dyadic_tendsto.comp hI.tendsto_atTop)
  obtain ⟨g, hg', hgc, hHg⟩ := holder_of_strong_limit (hV p) ((hVQ p).trans hsub)
    ht hα hH v hv hvH
  exact ⟨g, H, hH, hg', hgc, hHg⟩

end SpontaneousStochasticity.Deductions.BoundedResolvent
