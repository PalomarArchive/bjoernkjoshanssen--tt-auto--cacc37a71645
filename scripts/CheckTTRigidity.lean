module

public import RequestProject.TT.Rigidity

#print axioms TT.Rigidity.independent_columns
#print axioms TT.Rigidity.exists_cover
#print axioms TT.Rigidity.generic_list
#print axioms TT.Rigidity.compare_all
#print axioms TT.inducedByBorel
#print axioms TT.rigidity

open TT

-- Check the exact statements from a separate module.
example (π : TTDegree ≃o TTDegree) : InducedByBorel π := inducedByBorel π
example (π : TTDegree ≃o TTDegree) : π = OrderIso.refl TTDegree := rigidity π
