import Four.Statement

/-!
A gluing of two pairs is recorded in four labelled positions. In each
opposite pair, express the scale factor with its first coefficient
reduced modulo the second generator. This computes the two contributions
to the discrepancy without reference to any large denumerant.
-/
namespace Four
set_option autoImplicit false

structure Gluing (a : Vec) where
  i : I
  j : I
  k : I
  l : I
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  P : ℤ
  Q : ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  ppos : 0 < P
  qpos : 0 < Q
  apos : 0 < A
  bpos : 0 < B
  cpos : 0 < C
  dpos : 0 < D
  scales : IsCoprime P Q
  first : IsCoprime A B
  second : IsCoprime C D
  ai : a i=P*A
  aj : a j=P*B
  ak : a k=Q*C
  al : a l=Q*D
  u : ℤ
  v : ℤ
  w : ℤ
  z : ℤ
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  hz : 0 ≤ z
  ub : u < B
  wd : w < D
  exprQ : Q = A*u+B*v
  exprP : P = C*w+D*z

def contribution (A B u v : ℤ) :=
  if v < A then max (A*u) (B*v) else A*B

def disc {a : Vec} (d : Gluing a) :=
  d.P*d.Q - d.P*contribution d.A d.B d.u d.v - d.Q*contribution d.C d.D d.w d.z

def classification : Prop :=
  ∀ (a : Vec) (f g : ℤ), (∀ i, 0 < a i) →
    ¬ InS a f → (∀ t, f < t → InS a t) → One a g → (∀ t, g < t → ¬ One a t) →
    ((g < f ↔ ∃ d : Gluing a, 0 < disc d) ∧ ∀ d : Gluing a, f-g = disc d)

end Four
