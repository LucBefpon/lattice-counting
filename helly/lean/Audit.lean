import Shallow.Branch
import Shallow.Distinct
import Shallow.Forms
import Shallow.Growth
import Shallow.Rows
import Shallow.Rule
import Shallow.Single
import Shallow.Sparse
import Shallow.Wet
import Shallow.Window

example : Shallow.singleLaw := Shallow.single
#print axioms Shallow.single
example : Shallow.sparseLaw := Shallow.sparse
#print axioms Shallow.sparse
example : Shallow.wetLaw := Shallow.wet
#print axioms Shallow.wet
example : Shallow.rowLaw := Shallow.rows
#print axioms Shallow.rows
example : Shallow.Branch.growthLaw := Shallow.Branch.growth
#print axioms Shallow.Branch.growth
