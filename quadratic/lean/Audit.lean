import Conic.Away
import Conic.Base
import Conic.Bilinear
import Conic.Block
import Conic.Bound
import Conic.Box
import Conic.CRT
import Conic.Certificate
import Conic.Decode
import Conic.Encode
import Conic.Equal
import Conic.Gap
import Conic.Hubs
import Conic.Labels
import Conic.Linear
import Conic.Network
import Conic.Prefix
import Conic.Products
import Conic.Quadratic
import Conic.Rule
import Conic.Shape
import Conic.Slack
import Conic.Sync
import Conic.Transfer

example : Conic.smallProducts := Conic.rigid
#print axioms Conic.rigid
example : Conic.syncLaw := Conic.synchronize
#print axioms Conic.synchronize
example : Conic.labelLaw := Conic.label_test
#print axioms Conic.label_test
example : Conic.transferLaw := Conic.transfer
#print axioms Conic.transfer
example : Conic.equationLaw := Conic.equations
#print axioms Conic.equations
example : Conic.squarefreeLaw := Conic.squarefree
#print axioms Conic.squarefree
