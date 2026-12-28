module

public import SpontaneousStochasticity.Interfaces.Gridselect
import SpontaneousStochasticity.SelectionGrid.GridEvent
import SpontaneousStochasticity.SelectionGrid.Scales

/-! # Selection grid bounds and full-measure events -/

public section

namespace SpontaneousStochasticity.SelectionGrid

theorem selectionGridEventStmt_holds : Interfaces.Gridselect.selectionGridEventStmt :=
  @selectionGridEventStmt_cond

theorem limitKmStmt_holds : Interfaces.Gridselect.limitKmStmt :=
  @limitKmStmt_cond

end SpontaneousStochasticity.SelectionGrid
