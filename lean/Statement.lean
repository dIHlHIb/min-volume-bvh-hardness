import Rays

/- The reduction theorem, with its source and target independent of the algorithms. -/
namespace Fan

-- An ordered length scale. The laws below suffice for arbitrary real branch
-- positions. The embedding preserves and reflects order on the integer inputs.
structure Scale (A : Type) where
  add : A → A → A
  le : A → A → Prop
  num : Nat → A
  trans : ∀ {a b c}, le a b → le b c → le a c
  refl : ∀ a, le a a
  antisymm : ∀ {a b}, le a b → le b a → a = b
  total : ∀ a b, le a b ∨ le b a
  plus : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  cancel : ∀ {a b c}, le (add a c) (add b c) → le a b
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  zero : ∀ a, add a (num 0) = a
  embed : ∀ m n, num (m+n) = add (num m) (num n)
  compare : ∀ m n, le (num m) (num n) ↔ m ≤ n

section
variable {A : Type} (s : Scale A)
def point (p : Pt) := (s.num p.1, s.num p.2)
def altitude (p : A × A) := s.add p.1 p.2

/-- A finite monotone branching description. A step may bend, and a terminal
can occur at a branch via a stop on a zero-length arm. -/
inductive Embedded : A × A → List Pt → A → Prop where
  | stop (p) : Embedded (point s p) [p] (s.num 0)
  | move {p q : A × A} {l t d} :
      s.le p.1 q.1 → s.le p.2 q.2 → s.add (altitude s p) d = altitude s q →
      Embedded q l t → Embedded p l (s.add d t)
  | fork {p l r a b} : Embedded p l a → Embedded p r b → Embedded p (l ++ r) (s.add a b)

def steiner (l : List Pt) (K : Nat) : Prop :=
  ∃ o t, List.Perm o l ∧ Embedded s (point s (0,0)) o t ∧ s.le t (s.num K)
end

def baseTip (M : Nat) (p : Pt) : Pt := ((scaled M p).1, (scaled M p).2.1)
def leftRay (M : Nat) (q : Sep) (c : Cell) : Pt :=
  if c.2 then baseTip M c.1 else q c.1 false
def rightRay (M : Nat) (q : Sep) (c : Cell) : Pt :=
  if c.2 then q c.1 true else baseTip M c.1

/-- Each cell has vertices O, Z and its two oriented base rays.
Sharing an endpoint means sharing a triangular face. -/
inductive Chain (M : Nat) (q : Sep) : Pt → List Cell → Pt → Prop where
  | nil (p) : Chain M q p [] p
  | cons {c cs z} : ccw (leftRay M q c) (rightRay M q c) →
      Chain M q (rightRay M q c) cs z → Chain M q (leftRay M q c) (c :: cs) z

def separated (M : Nat) (q : Sep) (c d : Cell) :=
  rightRay M q c = leftRay M q d ∨ ccw (rightRay M q c) (leftRay M q d)

def fanMesh (l : List Pt) (M : Nat) (q : Sep) : Prop :=
  ∃ cs, cs.Perm (cells l) ∧ Chain M q (2*M,0) cs (0,2*M) ∧
    cs.Pairwise (separated M q) ∧
    ∀ c ∈ cs, ∀ v ∈ corners M q c,
      v.1 ≤ 2*M*M ∧ v.2.1 ≤ 2*M*M ∧ v.2.2 ≤ 2*M

def budget (l : List Pt) (M U K : Nat) : Int :=
  ((2*M)^3 * (fixed l M + 2*M*K + bound l.length U) : Nat) -
  (((2*M)^3 * (2*M*total height l) : Nat) : Int)

def volumeYes (l : List Pt) (M : Nat) (q : Sep) (B : Int) : Prop :=
  ∃ t, (order t).Perm (cells l) ∧ (score M q t : Int) ≤ B

/-- The quantitative many-one reduction for the common-edge family. -/
def FanReduction : Prop :=
  ∀ l : List Pt, ∀ U K, l ≠ [] → l.Nodup → inside l U → K ≤ total height l →
    let M := scaleBase l.length U
    ∃ q, fanMesh l M q ∧ (budget l M U K).natAbs ≤ 80 * l.length * M^5 ∧
      ∀ {A : Type} (s : Scale A), steiner s l K ↔ volumeYes l M q (budget l M U K)

end Fan
