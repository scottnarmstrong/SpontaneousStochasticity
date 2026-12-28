module

public import SpontaneousStochasticity.Statements.Defs.DirichletTrial

public section

set_option autoImplicit false

namespace SpontaneousStochasticity

open Filter Homogenization MeasureTheory TopologicalSpace
open scoped Distributions Topology

/-- A trial sequence converges distributionally after extending its currents
by zero. A vector distribution is represented by its scalar components. -/
@[expose] noncomputable def IsCurrentLimit {d : ℕ} {Q : Opens (Vec d)}
    (trial : ℕ → DirichletTrial Q)
    (J : Fin d → 𝓓'((⊤ : Opens (Vec d)), ℝ)) : Prop :=
  ∀ (i : Fin d) (psi : 𝓓((⊤ : Opens (Vec d)), ℝ)),
    Tendsto (fun n => ∫ x in (Q : Set (Vec d)), (trial n).2.1.1 x i * psi x)
      atTop (𝓝 (J i psi))

end SpontaneousStochasticity
