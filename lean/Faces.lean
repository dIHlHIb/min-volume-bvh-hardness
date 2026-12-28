import Mesh

/-! # Face-to-face intersections by separation through the common axis

Only addition and order of the barycentric coefficients are needed.
Coordinates in the input are integers. Multiplication by them is repeated addition. -/

namespace Fan
variable {A : Type} (s : Scale A)

def times : Nat → A → A
  | 0, _ => s.num 0
  | n+1, a => s.add (times n a) a

private theorem zeroLeft (x : A) : s.add (s.num 0) x = x := by rw [s.comm, s.zero]

private theorem times_zero (n : Nat) : times s n (s.num 0) = s.num 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times, ih, s.zero]

private theorem times_add (m n : Nat) (a : A) :
    times s (m+n) a = s.add (times s m a) (times s n a) := by
  induction n with
  | zero => rw [Nat.add_zero, times, s.zero]
  | succ n ih => rw [Nat.add_succ, times, ih, times, s.assoc]

private theorem times_mul (m n : Nat) (a : A) :
    times s m (times s n a) = times s (m*n) a := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [times, ih, Nat.succ_mul, times_add]

private theorem times_distrib (m : Nat) (a b : A) :
    times s m (s.add a b) = s.add (times s m a) (times s m b) := by
  induction m with
  | zero => simp only [times, s.zero]
  | succ m ih =>
    simp only [times, ih]
    rw [s.assoc, ← s.assoc (times s m b), s.comm (times s m b) a, s.assoc a, ← s.assoc]

private theorem times_le {m n : Nat} {a : A} (ha : s.le (s.num 0) a) (h : m ≤ n) :
    s.le (times s m a) (times s n a) := by
  induction h with
  | refl => exact s.refl _
  | step _ ih =>
    rw [times]
    exact s.trans (by rw [s.zero]; exact ih) (s.plus (s.refl _) ha)

private theorem forceZero {m n : Nat} {a : A} (ha : s.le (s.num 0) a) (h : m < n)
    (e : s.le (times s n a) (times s m a)) : a = s.num 0 := by
  have h1 := s.trans (times_le s ha (show m+1 ≤ n from h)) e
  rw [times, s.comm] at h1
  apply s.antisymm _ ha
  apply s.cancel (c := times s m a)
  rw [zeroLeft]; exact h1

private theorem tight {a b c d : A} (ha : s.le a b) (hc : s.le c d)
    (h : s.le (s.add b d) (s.add a c)) : s.le b a ∧ s.le d c := by
  constructor
  · exact s.cancel (s.trans (s.plus (s.refl b) hc) h)
  · rw [s.comm b d, s.comm a c] at h
    exact s.cancel (s.trans (s.plus (s.refl d) ha) h)

/-- Horizontal projection of a point with off-axis weights a,b. -/
def projection (p q : Pt) (a b : A) : A × A :=
  (s.add (times s p.1 a) (times s q.1 b), s.add (times s p.2 a) (times s q.2 b))

variable {p q r t z : Pt} {a b c d : A}

private theorem cuttingPlane (hp : ccw p z) (hq : q = z ∨ ccw q z)
    (hr : r = z ∨ ccw z r) (ht : ccw z t)
    (ha : s.le (s.num 0) a) (hb : s.le (s.num 0) b)
    (hc : s.le (s.num 0) c) (hd : s.le (s.num 0) d)
    (e : projection s p q a b = projection s r t c d) :
    a = s.num 0 ∧ d = s.num 0 ∧ (q = z ∨ b = s.num 0) ∧ (r = z ∨ c = s.num 0) := by
  have hp' : z.1*p.2 < z.2*p.1 := by rw [Nat.mul_comm, Nat.mul_comm z.2]; exact hp
  have hq' : z.1*q.2 ≤ z.2*q.1 := by
    rcases hq with rfl | h
    · exact Nat.le_of_eq (Nat.mul_comm _ _)
    · rw [Nat.mul_comm, Nat.mul_comm z.2]; exact Nat.le_of_lt h
  have hr' : z.2*r.1 ≤ z.1*r.2 := by
    rcases hr with rfl | h
    · exact Nat.le_of_eq (Nat.mul_comm _ _)
    · exact Nat.le_of_lt h
  have h1 := times_le s ha (Nat.le_of_lt hp')
  have h2 := times_le s hb hq'
  have h3 := times_le s hc hr'
  have h4 := times_le s hd (Nat.le_of_lt ht)
  have ex := congrArg (fun v => times s z.2 v.1) e
  have ey := congrArg (fun v => times s z.1 v.2) e
  simp only [projection, times_distrib, times_mul] at ex ey
  have left := s.plus h1 h2
  have right := s.plus h3 h4
  have hleft := right
  rw [← ex, ← ey] at hleft
  rw [ex, ey] at left
  obtain ⟨i,j⟩ := tight s h1 h2 hleft
  obtain ⟨k,l⟩ := tight s h3 h4 left
  refine ⟨forceZero s ha hp' i, forceZero s hd ht l, ?_, ?_⟩
  · rcases hq with h | h
    · exact .inl h
    · exact .inr (forceZero s hb (by rw [Nat.mul_comm, Nat.mul_comm z.2]; exact h) j)
  · rcases hr with h | h
    · exact .inl h
    · exact .inr (forceZero s hc h k)

theorem projection_separation (hp : ccw p q) (ht : ccw r t) (h : q = r ∨ ccw q r)
    (ha : s.le (s.num 0) a) (hb : s.le (s.num 0) b)
    (hc : s.le (s.num 0) c) (hd : s.le (s.num 0) d)
    (e : projection s p q a b = projection s r t c d) :
    a = s.num 0 ∧ d = s.num 0 ∧ (q = r ∨ (b = s.num 0 ∧ c = s.num 0)) := by
  rcases h with rfl | h
  · have eq := cuttingPlane s hp (.inl rfl) (.inl rfl) ht ha hb hc hd e
    exact ⟨eq.1, eq.2.1, .inl rfl⟩
  · have l := cuttingPlane s hp (.inl rfl) (.inr h) (transCross h ht) ha hb hc hd e
    have k := cuttingPlane s (transCross hp h) (.inr h) (.inl rfl) ht ha hb hc hd e
    have ne : q ≠ r := by
      intro e; subst r
      unfold ccw at h; rw [Nat.mul_comm] at h
      exact Nat.lt_irrefl _ h
    exact ⟨l.1,l.2.1,.inr ⟨k.2.2.1.resolve_left ne,l.2.2.2.resolve_left (Ne.symm ne)⟩⟩

/-- Weights of the two radial vertices and apex. The remaining weight goes to O. -/
def tetra (H : Nat) (p q : Pt) (x : (A × A) × A) : Prop :=
  ∃ a b z, s.le (s.num 0) a ∧ s.le (s.num 0) b ∧ s.le (s.num 0) z ∧
    s.le (s.add (s.add a b) z) (s.num 1) ∧ x = (projection s p q a b, times s H z)

def face (H : Nat) (q : Pt) (x : (A × A) × A) : Prop :=
  ∃ b z, s.le (s.num 0) b ∧ s.le (s.num 0) z ∧ s.le (s.add b z) (s.num 1) ∧
    x = ((times s q.1 b, times s q.2 b), times s H z)

def edge (H : Nat) (x : (A × A) × A) : Prop :=
  ∃ z, s.le (s.num 0) z ∧ s.le z (s.num 1) ∧ x = ((s.num 0, s.num 0), times s H z)

/-- Exact intersection as a shared face OQZ or just OZ. -/
theorem faces (H : Nat) (hp : ccw p q) (ht : ccw r t) (h : q = r ∨ ccw q r)
    (x : (A × A) × A) :
    tetra s H p q x ∧ tetra s H r t x ↔ if q = r then face s H q x else edge s H x := by
  constructor
  · rintro ⟨⟨a,b,z,ha,hb,hz,hbnd,rfl⟩,⟨c,d,w,hc,hd,_,_,he⟩⟩
    obtain ⟨rfl,_,cases⟩ := projection_separation s hp ht h ha hb hc hd (congrArg Prod.fst he)
    rw [zeroLeft] at hbnd
    split
    · exact ⟨b,z,hb,hz,hbnd,by simp [projection, times_zero, zeroLeft]⟩
    · rename_i hne
      rw [(cases.resolve_left hne).1] at hbnd ⊢
      rw [zeroLeft] at hbnd
      exact ⟨z,hz,hbnd,by simp [projection, times_zero, zeroLeft]⟩
  · split
    · rename_i eq
      subst r
      rintro ⟨b,z,hb,hz,hbnd,rfl⟩
      exact ⟨⟨_,b,z,s.refl _,hb,hz,by rwa [zeroLeft],by simp [projection, times_zero, zeroLeft]⟩,
        ⟨b,_,z,hb,s.refl _,hz,by rwa [s.zero],by simp [projection, times_zero, s.zero]⟩⟩
    · rintro ⟨z,hz,hbnd,rfl⟩
      constructor <;> exact ⟨_,_,z,s.refl _,s.refl _,hz,by simpa only [zeroLeft],
        by simp [projection, times_zero, zeroLeft]⟩
/-- Apply the separation argument to the chain whose cells are charged by score. -/
def fits (M : Nat) (f : Sep) (i j : Cell) : Prop :=
  ∀ x, tetra s (2*M) (leftRay M f i) (rightRay M f i) x ∧
         tetra s (2*M) (leftRay M f j) (rightRay M f j) x ↔
    if rightRay M f i = leftRay M f j then face s (2*M) (rightRay M f i) x
    else edge s (2*M) x

theorem intersections {M : Nat} {f : Sep} {l : List Pt} (h : fanMesh l M f) :
    ∃ cs, cs.Perm (cells l) ∧ Chain M f (2*M,0) cs (0,2*M) ∧ cs.Pairwise (fits s M f) := by
  obtain ⟨cs, perm, chain, order, _⟩ := h
  have directed : ∀ {a b cs}, Chain M f a cs b →
      ∀ i ∈ cs, ccw (leftRay M f i) (rightRay M f i) := by
    intro a b cs ch
    induction ch with
    | nil => simp
    | cons h _ ih =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h
      · exact ih _ hi
  refine ⟨cs, perm, chain, order.imp_of_mem ?_⟩
  intro i j hi hj sep x
  exact faces s _ (directed chain i hi) (directed chain j hj) sep x

#print axioms faces
#print axioms intersections
end Fan
