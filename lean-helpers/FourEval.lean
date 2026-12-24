/-! Eliminate the all-ones vector in the matrix 336*S (replace last row and column
by sums, then take Schur complement, scaled by total t). The resulting 3×3
symmetric matrix has positive diagonal d,e,f and negative offdiagonal -g,-h,-i
(indexed by opposite vertex). Test positive definiteness before adding b.
Otherwise exhaust b on first three vertices, then remaining b at each vertex
using parity and a divisibility filter. If singular, check cofactor mod 101. -/
namespace P58.Four

def run (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => f 0
  | m+1 => f (m+1) && run m f

structure Raw where
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  i : Nat
  x : Nat
  y : Nat
  z : Nat
  t : Nat
  a : Nat
  b : Nat
  c : Nat
  factor : Nat

def nonsq (n : Nat) := run 100 fun i => n % 101 != i*i % 101

def minor (W : Raw) (p q r g h i : Nat) :=
  W.x*W.x*(q*r-g*g) + W.y*W.y*(p*r-h*h) + W.z*W.z*(p*q-i*i) +
  2*W.x*W.y*(r*i+g*h) + 2*W.x*W.z*(q*h+i*g) + 2*W.y*W.z*(p*g+i*h)

def small (p q r g h i : Nat) := p*g*g + q*h*h + r*i*i + 2*g*h*i

def test (W : Raw) (p q r g h i : Nat) : Bool :=
  p*q*r != small p q r g h i ||
    (p*q ≥ i*i && q*r ≥ g*g && p*r ≥ h*h && nonsq (W.factor * W.t * minor W p q r g h i))

def inner (W : Raw) (d e f g h i a b c : Nat) : Bool :=
  run (a/2) fun s =>
  let p := d + 7*W.t*(a-2*s)
  run (b/2) fun t =>
  let q := e + 7*W.t*(b-2*t)
  (p*g*g + q*h*h + 2*g*h*i) % (p*q-i*i) != 0 ||
  run (c/2) fun u =>
  let r := f + 7*W.t*(c-2*u)
  test W p q r g h i

def outer (W : Raw) : Bool :=
  (W.d * W.e > W.i*W.i && W.d * W.e * W.f > small W.d W.e W.f W.g W.h W.i) ||
  run (min W.a W.b) fun i => run (min (W.a-i) W.c) fun h =>
  run (min (W.b-i) (W.c-h)) fun g =>
  inner W (W.d+7*W.t*(h+i)) (W.e+7*W.t*(g+i)) (W.f+7*W.t*(g+h))
    (W.g+7*W.t*g) (W.h+7*W.t*h) (W.i+7*W.t*i) (W.a-i-h) (W.b-i-g) (W.c-h-g)

structure Edges where
  u : Nat
  v : Nat
  w : Nat
  l : Nat
  m : Nat
  n : Nat

def Edges.sum (E : Edges) := E.u+E.v+E.w+E.l+E.m+E.n

def Edges.x (E : Edges) := E.v+E.w+E.l
def Edges.y (E : Edges) := E.u+E.w+E.m
def Edges.z (E : Edges) := E.u+E.v+E.n

def diag (t d g a r : Nat) := (56*(40+d*d+g)+8*a)*t - (56*13*d*t+r*r)
def off (t d e g a r s : Nat) := r*s+(336*g+48*a)*t - (56*d*e*t)
def row (d g a : Nat) := 2240-(280*d+280*g+40*a)
def remn (d g a : Nat) := 2+7*d-(g+a)

def raw (d e f : Nat) (G A : Edges) : Raw :=
  let t := 6720 - (560*G.sum+80*A.sum)
  let x := row d G.x A.x
  let y := row e G.y A.y
  let z := row f G.z A.z
  ⟨diag t d G.x A.x x, diag t e G.y A.y y, diag t f G.z A.z z,
    off t e f G.u A.u y z, off t d f G.v A.v x z, off t d e G.w A.w x y,
    x, y, z, t, remn d G.x A.x, remn e G.y A.y, remn f G.z A.z, if A.sum == 1 then 6 else 2⟩

def trial (d e f : Nat) (G A : Edges) : Bool :=
  let W := raw d e f G A
  W.d > 0 && W.e > 0 && W.f > 0 && W.g > 0 && W.h > 0 && W.i > 0 && W.x > 0 && W.y > 0 && W.z > 0 && W.t > 0 && outer W

def ass (d e f : Nat) (G : Edges) (x : Nat) :=
  run x fun u => run (x-u) fun v => run (x-u-v) fun w => run (x-u-v-w) fun l =>
  run (x-u-v-w-l) fun m => trial d e f G ⟨u,v,w,l,m,x-u-v-w-l-m⟩

def segment (d e f u v w : Nat) :=
  run 1 fun l => run 1 fun m => run 1 fun n =>
  let G : Edges := ⟨u,v,w,l,m,n⟩
  (G.sum != 4 || ass d e f G 1) && (G.sum != 3 || ass d e f G 3)

def solve (d e f : Nat) :=
  run 1 fun u => run 1 fun v => run 1 fun w => segment d e f u v w

set_option maxHeartbeats 0
