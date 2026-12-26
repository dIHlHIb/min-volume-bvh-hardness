import Grid
namespace Fan

-- Two distinct cells for each terminal. The side selects the short ray.
abbrev Cell := Pt × Bool
abbrev Sep := Pt → Bool → Pt
abbrev Vertex := Nat × Nat × Nat

def cells (l : List Pt) : List Cell :=
  l.map (fun p => (p,false)) ++ l.map (fun p => (p,true))

def tipXY (M : Nat) (p : Pt) : Pt := (M-2*p.1, M-1-2*p.2)
def between (M : Nat) (p q : Pt) : Pt :=
  ((tipXY M p).1 + (tipXY M q).1, (tipXY M p).2 + (tipXY M q).2)

theorem between_short (M : Nat) (p q : Pt) : sw (between M p q) (2*M,2*M) := by
  simp only [sw, between, tipXY]; omega

def scaled (M : Nat) (p : Pt) : Vertex :=
  (2*M*(M-2*p.1), 2*M*(M-1-2*p.2), 2*M)

def join (a b : Vertex) : Vertex :=
  (max a.1 b.1, max a.2.1 b.2.1, max a.2.2 b.2.2)

-- Each tetrahedron includes the origin, so the lower corner is fixed.
def corners (M : Nat) (q : Sep) (c : Cell) : List Vertex :=
  let s := q c.1 c.2
  let a := scaled M c.1
  [(0,0,0), (0,0,2*M), (s.1,s.2,0), (a.1,a.2.1,0)]

inductive MeshTree where
  | leaf (c : Cell)
  | node (a b : MeshTree)
open MeshTree

def order : MeshTree → List Cell
  | leaf c => [c]
  | node a b => order a ++ order b

def forgetSide : MeshTree → Tree
  | leaf c => .tip c.1
  | node a b => .fork (forgetSide a) (forgetSide b)

def twins : Tree → MeshTree
  | .tip p => node (leaf (p,false)) (leaf (p,true))
  | .fork l r => node (twins l) (twins r)

def upper (M : Nat) (q : Sep) : MeshTree → Vertex
  | leaf c => (corners M q c).foldr join (0,0,0)
  | node a b => join (upper M q a) (upper M q b)

def volume (a : Vertex) := a.1 * a.2.1 * a.2.2
def score (M : Nat) (q : Sep) : MeshTree → Nat
  | leaf c => volume (upper M q (leaf c))
  | node a b => score M q a + score M q b + volume (upper M q (node a b))

def short (l : List Pt) (M : Nat) (q : Sep) :=
  ∀ p ∈ l, ∀ side, sw (q p side) (2*M,2*M)

theorem erase_order (t : MeshTree) : labels (forgetSide t) = (order t).map Prod.fst := by
  induction t <;> simp [forgetSide, labels, order, *]

theorem erase_perm {l : List Pt} {t : MeshTree} (h : (order t).Perm (cells l)) :
    (labels (forgetSide t)).Perm (l ++ l) := by
  rw [erase_order]
  simpa [cells, List.map_map, Function.comp_def] using h.map Prod.fst

theorem twins_order (t : Tree) : (order (twins t)).Perm (cells (labels t)) := by
  induction t with
  | tip => exact .refl _
  | fork l r hl hr =>
    simp only [twins, order, labels]
    apply (hl.append hr).trans
    simp only [cells, List.map_append, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem twins_erase (t : Tree) : forgetSide (twins t) = expand t := by
  induction t <;> simp [forgetSide, expand, twins, *]

theorem join_scaled (M : Nat) (a b : Pt) :
    join (scaled M a) (scaled M b) = scaled M (meet a b) := by
  have h (c x y : Nat) :
      max (2*M*(c-2*x)) (2*M*(c-2*y)) = 2*M*(c-2*min x y) := by
    by_cases e : x ≤ y
    · rw [Nat.min_eq_left e, Nat.max_eq_left (Nat.mul_le_mul_left _ (by omega))]
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_right (Nat.mul_le_mul_left _ (by omega))]
  simp [join, scaled, meet, h]

theorem enclosing (M U : Nat) (q : Sep) (t : MeshTree) (hm : 2*U+1 < M)
    (h : inside (labels (forgetSide t)) U) (hq : short (labels (forgetSide t)) M q) :
    upper M q t = scaled M (root (forgetSide t)) := by
  induction t with
  | leaf c =>
    have a := h c.1 (by simp [forgetSide, labels])
    have b := hq c.1 (by simp [forgetSide, labels]) c.2
    simp only [sw] at a b
    have x : (q c.1 c.2).1 ≤ 2*M*(M-2*c.1.1) :=
      Nat.le_trans b.1 (Nat.le_mul_of_pos_right _ (by omega))
    have y : (q c.1 c.2).2 ≤ 2*M*(M-1-2*c.1.2) :=
      Nat.le_trans b.2 (Nat.le_mul_of_pos_right _ (by omega))
    simp [upper, corners, scaled, join, forgetSide, root, Nat.max_eq_right x, Nat.max_eq_right y]
  | node a b ha hb =>
    rw [upper, ha (in_fork h).1 (fun p hp => hq p (List.mem_append_left _ hp)),
      hb (in_fork h).2 (fun p hp => hq p (List.mem_append_right _ hp)), join_scaled]
    rfl

theorem scaled_score (M U : Nat) (q : Sep) (t : MeshTree) (hm : 2*U+1 < M)
    (h : inside (labels (forgetSide t)) U) (hq : short (labels (forgetSide t)) M q) :
    score M q t = (2*M)^3 * cost M (forgetSide t) := by
  have v (u : MeshTree) (a : inside (labels (forgetSide u)) U)
      (b : short (labels (forgetSide u)) M q) :
      volume (upper M q u) = (2*M)^3 * box M (root (forgetSide u)) := by
    rw [enclosing M U q u hm a b]
    simp only [volume, scaled, box, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  induction t with
  | leaf c => exact v _ h hq
  | node a b ha hb =>
    rw [score, v _ h hq, ha (in_fork h).1 (fun p hp => hq p (List.mem_append_left _ hp)),
      hb (in_fork h).2 (fun p hp => hq p (List.mem_append_right _ hp))]
    simp only [forgetSide, cost, root, Nat.mul_add]

def withinBudget (l : List Pt) (U K : Nat) (q : Sep) :=
  let M := scaleBase l.length U
  ∃ t, (order t).Perm (cells l) ∧
    score M q t + (2*M)^3 * (2*M*total height l) ≤
      (2*M)^3 * (fixed l M + 2*M*K + bound l.length U)

theorem integerReduction (l : List Pt) (U K : Nat) (q : Sep) (hn : l ≠ [])
    (nd : l.Nodup) (h : inside l U) (hq : short l (scaleBase l.length U) q) :
    network l K ↔ withinBudget l U K q := by
  let M := scaleBase l.length U
  have hm : 2*U+1 < M := (gap _ _).2
  have calcScore (t : MeshTree) (hp : (order t).Perm (cells l)) :
      score M q t = (2*M)^3 * cost M (forgetSide t) := by
    have mem (p) (a : p ∈ labels (forgetSide t)) : p ∈ l := by
      simpa using (erase_perm hp).mem_iff.mp a
    exact scaled_score M U q t hm (fun p a => h p (mem p a)) (fun p a => hq p (mem p a))
  rw [lattice l K hn nd]
  constructor
  · rintro ⟨o, n, ho, hd, he⟩
    obtain ⟨t, ht, _, hl⟩ := normalize hd
    rw [← ht] at ho
    simp [height] at hl
    have hp : (order (twins t)).Perm (cells l) :=
      (twins_order t).trans ((ho.map _).append (ho.map _))
    refine ⟨twins t, hp, ?_⟩
    rw [calcScore _ hp, twins_erase, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    have hb := residualBound t U (fun p a => h p (ho.mem_iff.mp a))
    rw [ho.length_eq] at hb
    have a := expanded t l U M h hm ho
    unfold shifted at a
    rw [a]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans hl he)) _) hb
  · rintro ⟨t, hp, hb⟩
    apply (threshold l U K hn h).mpr
    refine ⟨forgetSide t, erase_perm hp, ?_⟩
    rw [calcScore t hp, ← Nat.mul_add] at hb
    have a : 0 < (2*M)^3 := Nat.pow_pos (by omega)
    exact Nat.le_of_mul_le_mul_left hb a
end Fan
