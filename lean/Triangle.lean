import Std

/-!
Selected integer identities for the preprint
"Arbitrary finite fluctuations in rational triangles and three-variable denumerants".

These lemmas check steps of the proof. The existence and size bounds
for the parameters and the full counting theorems remain paper proofs.
-/
namespace Triangle
set_option autoImplicit false

/-- The two row additions of Section 2 preserve the determinant. -/
theorem shear (p d r e w : Int) (h : p * e - r * d = 1) :
    let r' := r + w * p
    let e' := e + w * d
    p * e' - r' * d = 1 ∧ (p + r') * e' - r' * (d + e') = 1 := by
  dsimp
  constructor <;> grind

/-- A single summand of the telescoping calculation for the second difference. -/
theorem telescope (p r w : Int) :
    let r' := r + w * p
    w * (p - 1)^2 + r'^2 =
      (p + r') * r' - p * r - 2 * (r' - r) + w := by
  dsimp
  grind

/-- Slack variables for the two sloping edges and the vertical cap.
The hypothesis on d is the parameter identity in Section 5. -/
theorem slacks (R b c d L t i y : Int) (hd : c * R^2 - b * L = d) :
    let Q := b + c * R
    let x := R - 1 - i
    let u := R * y - L * t + i
    let w := c * (i + R * t) - b * y
    Q * x + b * u + R * w = Q * (R - 1) + d * t := by
  dsimp
  subst d
  grind

/-- The change of weights turns an arithmetic progression into consecutive
arguments. The integer h certifies a modular inverse of d. -/
theorem consecutive (P Q d h D b R m x u w z : Int)
    (hinv : P * d - 1 = Q * h)
    (hsol : Q * x + b * u + R * w = D + d * z) :
    let rho := P - 1 - h * z
    Q * (P * x + rho - m * u - w) + (P * b + m * Q) * u + (P * R + Q) * w =
      P * D + Q * (P - 1) + z := by
  dsimp
  have hz := congrArg (fun a : Int => a * z) hinv
  have hp := congrArg (fun a : Int => P * a) hsol
  grind

#print axioms shear
#print axioms telescope
#print axioms slacks
#print axioms consecutive
end Triangle
