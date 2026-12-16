import PathSum.Approx
import PathSum.Choice
import PathSum.Core
import PathSum.Cycle
import PathSum.Divisor
import PathSum.Marks
import PathSum.Pack
import PathSum.Residues
import PathSum.Source
import PathSum.Split
import PathSum.Statement

example : PathSum.splitLaw := PathSum.split
#print axioms PathSum.split
example : PathSum.pathLaw := PathSum.path_exact
#print axioms PathSum.path_exact
example : PathSum.cycleLaw := PathSum.cycle_exact
#print axioms PathSum.cycle_exact
example : PathSum.residueLaw := PathSum.residues
#print axioms PathSum.residues
example : PathSum.subsetLaw := PathSum.subsets
#print axioms PathSum.subsets
example : PathSum.encodingLaw := PathSum.encoding
#print axioms PathSum.encoding
