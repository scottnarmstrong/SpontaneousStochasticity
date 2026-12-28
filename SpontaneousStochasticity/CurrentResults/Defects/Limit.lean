module

public import SpontaneousStochasticity.CurrentResults.Interfaces.Domain
import SpontaneousStochasticity.CurrentResults.Defects.Physical
import SpontaneousStochasticity.Domain.Close.DefectLimit
import SpontaneousStochasticity.Yaglom.Defect.Common

/-! # The local energy limit from a uniform gradient estimate

The weak equation selects the same values and gradients as the convergent
unit approximation. The local balance then identifies the limit with the
intrinsic current pairing for any sequence satisfying the estimate.
-/

public section

namespace SpontaneousStochasticity.CurrentResults.Defects

open Filter Homogenization MeasureTheory TopologicalSpace Yaglom
open scoped Distributions ENNReal Topology

variable {d : ℕ} {γ : ℝ} {G : Opens (Vec d)}
  {u v : ScalarL2 (G : Set (Vec d))} {w : PosReal → H1Function (G : Set (Vec d))}

private theorem solution_bounds {K : Vec d → Mat d} (ha : UnitApproximation K G u v)
    (hw : ∀ r, UnitSolution K G (u - v) r (w r)) :
    Tendsto (fun r => (w r).toScalarL2) rightZero (𝓝 u) ∧
    ∀ r, ‖(w r).toScalarL2‖ ≤ ‖u - v‖ ∧
      2 * r.1 * ‖(w r).gradToHilbertVectorL2‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  obtain ⟨z, hz, hb⟩ := ha
  have he (r : PosReal) := (hb r).2.2.2 _ (hw r)
  refine ⟨hz.congr fun r => (he r).1.symm, fun r => ?_⟩
  rw [(he r).1, (he r).2]
  exact ⟨(hb r).2.1, (hb r).2.2.1⟩

/-- Step 4 of Lemma 10.9. A uniform negative Sobolev bound on the gradients
in a cube around the window suffices along the prescribed viscosities. -/
theorem limit_of_gradient (hg : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (k : OmegaReg d γ)
    (ha : UnitApproximation (anchoredStream hg k) G u v)
    (hw : ∀ r, UnitSolution (anchoredStream hg k) G (u - v) r (w r))
    (χ ζ : 𝓓(G, ℝ)) (hχζ : tsupport (⇑χ) ⊆ interior {x | ζ x = 1})
    {D : ℝ} (hD : IsLocalDissipation γ (anchoredStream hg k) u v χ D)
    (M : ℕ+) (hW : triadicCube d M ≤ G)
    (hζ : tsupport (⇑ζ) ⊆ (triadicCube d M : Set (Vec d)))
    (ν : ℕ → PosReal) (hν : Tendsto ν atTop rightZero)
    (C : ℝ) (hb : ∀ n, let Q := triadicCube d M
      let z := w (ν n)
      ∀ J : CurrentWithDivergence Q, ‖z.toScalarL2‖ ≤ ‖u - v‖ →
        ‖J.1.2‖ ≤ 2 * ‖u - v‖ →
        (currentEnergy hg k (ν n) (z.restrict Q.isOpen hW) J).toReal ≤ ‖u - v‖ ^ 2 →
        ∀ i, HasSobolevNormLE (-(3 * γ / 4))
          ((Q : Set (Vec d)).indicator (fun x => z.grad x i)) C) :
    Tendsto (fun n => ∫ x in (G : Set (Vec d)),
      χ x * (ν n).1 * vecNormSq ((w (ν n)).grad x)) atTop (𝓝 D) := by
  obtain ⟨hlim, hn⟩ := solution_bounds ha hw
  choose J hJ hdiv hnorm henergy using fun n =>
    physical_current hg k M hW (u - v) (ν n) (w (ν n)) (hw _) (hn _).1 (hn _).2
  have hν' : Tendsto (fun n => (ν n).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hν).mono_right nhdsWithin_le_nhds
  have hq : γ / 2 < 3 * γ / 4 := by linarith only [hg.1]
  have hq' : 3 * γ / 4 < γ := by linarith only [hg.1]
  obtain ⟨b, hpair, ht⟩ := Domain.domain_viscous_defect_limit hg k hq hq'
    (cube_domain d M) hW χ ζ hζ hχζ (fun n => (ν n).1) hν' (fun n => (ν n).2.le)
    (u - v) u (fun n => (w (ν n)).toScalarL2) (hlim.comp hν)
    (fun n => w (ν n)) J (fun _ => rfl) (fun n => (hn _).1) (fun n => (hn _).2)
    hJ hdiv C (fun n => hb n (J n) (hn _).1 (hnorm n) (henergy n))
  rw [defect_source_eq χ u v] at ht
  have he : IsLocalDissipation γ (anchoredStream hg k) u v χ
      (-(∫ x in (G : Set (Vec d)), χ x * u x * v x) - b.re) :=
    ⟨defect_source_integrable χ u v, b.re,
      ⟨_, ζ, hq, hq', hχζ, fun x hx => defect_windowGrad_zero χ (⇑u) hx,
        b, hpair, rfl⟩, rfl⟩
  rw [← defect_dissipation_unique he hD]
  exact ht

end SpontaneousStochasticity.CurrentResults.Defects
