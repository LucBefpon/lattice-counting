import Followup.SparseBound

/-!
# Axiom audit for all followup theorems

Prints the exact axioms used by every main strengthened theorem, baseline recovery
theorem, and sparse `O(v^2 log(v + 2))` theorem. Only the three standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) may appear; `sorryAx` must
never appear.
-/

#print axioms Followup.waves_bounded
#print axioms Followup.waves_recovers_baseline
#print axioms Followup.circuit_bounded
#print axioms Followup.circuit_recovers_baseline
#print axioms Followup.verifier_bounded
#print axioms Followup.verifier_recovers_baseline
#print axioms Followup.unbounded_scope_exponential_rows
#print axioms Followup.exists_factors_poly
#print axioms Followup.theorem11_with_factors
#print axioms Followup.theorem11_unconditional
#print axioms Followup.sparse_theorem11_with_factors
#print axioms Followup.sparse_designated_term_bound
#print axioms Followup.sparse_theorem11_unconditional
