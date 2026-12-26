import Std

/- Sections 2 and 3. Coordinates label terminals. Copies of a box have
   identical labels, with multiplicity enforced by list permutation. -/
namespace Fan
abbrev Pt := Nat × Nat
def sw (p q : Pt) := p.1 ≤ q.1 ∧ p.2 ≤ q.2
def meet (p q : Pt) : Pt := (min p.1 q.1, min p.2 q.2)
def height (p : Pt) := p.1 + p.2
def box (M : Nat) (p : Pt) := (M - 2*p.1) * (M - 1 - 2*p.2)
def residual (p : Pt) := 2*p.1 * (1 + 2*p.2)

theorem antitone (M : Nat) {p q : Pt} (h : sw p q) : box M q ≤ box M p := by
  unfold box
  unfold sw at h
  apply Nat.mul_le_mul <;> omega

def total (f : Pt → Nat) : List Pt → Nat
  | [] => 0
  | a :: l => f a + total f l

theorem total_add (f : Pt → Nat) (l r : List Pt) :
    total f (l ++ r) = total f l + total f r := by
  induction l <;> simp_all [total, Nat.add_assoc]

theorem total_perm (f : Pt → Nat) {l r : List Pt} (h : l.Perm r) :
    total f l = total f r := by
  induction h <;> simp_all [total] <;> omega

inductive Tree where
  | tip (p : Pt)
  | fork (l r : Tree)
open Tree

def labels : Tree → List Pt
  | tip p => [p]
  | fork l r => labels l ++ labels r

def root : Tree → Pt
  | tip p => p
  | fork l r => meet (root l) (root r)

def cost (M : Nat) : Tree → Nat
  | tip p => box M p
  | fork l r => cost M l + cost M r + box M (meet (root l) (root r))

def expand : Tree → Tree
  | tip p => fork (tip p) (tip p)
  | fork l r => fork (expand l) (expand r)

theorem expand_root (t : Tree) : root (expand t) = root t := by
  induction t <;> simp_all [root, expand, meet]

theorem expand_cost (M : Nat) (t : Tree) :
    cost M (expand t) = cost M t + 2 * total (box M) (labels t) := by
  induction t with
  | tip p => simp [expand, cost, root, meet, box, total, labels]; omega
  | fork l r hl hr => simp only [expand, cost, expand_root, labels, total_add, hl, hr]; omega

theorem expand_labels (t : Tree) :
    (labels (expand t)).Perm (labels t ++ labels t) := by
  induction t with
  | tip => exact .refl _
  | fork l r hl hr =>
    simp only [expand, labels]
    apply (hl.append hr).trans
    simp only [List.append_assoc]
    apply List.Perm.append_left
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := labels l) (l₂ := labels r)).append_right (labels r)

-- Either the leaf is the entire tree, or a parent can also be removed.
theorem remove (M : Nat) (t : Tree) (p : Pt) (hp : p ∈ labels t) :
    t = tip p ∨ ∃ u, (labels t).Perm (p :: labels u) ∧
      sw (root t) (root u) ∧ cost M u + 2 * box M p ≤ cost M t := by
  induction t with
  | tip q =>
    simp [labels] at hp
    rw [hp]
    exact .inl rfl
  | fork l r hl hr =>
    right
    simp only [labels, List.mem_append] at hp
    rcases hp with hp | hp
    · rcases hl hp with h | ⟨u, hu, hs, hc⟩
      · subst l
        have h : sw (meet p (root r)) p := by unfold sw meet; dsimp; omega
        refine ⟨r, .refl _, ?_, ?_⟩
        · simp only [root, sw, meet]; omega
        · simp only [cost, root]; have := antitone M h; omega
      · have h : sw (root (fork l r)) (root (fork u r)) := by
          simp only [sw, root, meet] at *; omega
        refine ⟨fork u r, hu.append_right (labels r), h, ?_⟩
        have := antitone M h
        simp only [cost, root] at *
        omega
    · rcases hr hp with h | ⟨u, hu, hs, hc⟩
      · subst r
        have h : sw (meet (root l) p) p := by unfold sw meet; dsimp; omega
        refine ⟨l, List.perm_append_comm, ?_, ?_⟩
        · simp only [root, sw, meet]; omega
        · simp only [cost, root]; have := antitone M h; omega
      · have h : sw (root (fork l r)) (root (fork l u)) := by
          simp only [sw, root, meet] at *; omega
        refine ⟨fork l u, (hu.append_left (labels l)).trans List.perm_middle, h, ?_⟩
        have := antitone M h
        simp only [cost, root] at *
        omega

theorem project (M : Nat) (extra base : List Pt) (hn : base ≠ [])
    (t : Tree) (h : (labels t).Perm (extra ++ base)) :
    ∃ u, (labels u).Perm base ∧ cost M u + 2 * total (box M) extra ≤ cost M t := by
  induction extra generalizing t with
  | nil => exact ⟨t, h, by simp [total]⟩
  | cons p ps ih =>
    have hm : p ∈ labels t := h.mem_iff.mpr (by simp)
    rcases remove M t p hm with e | ⟨v, hv, _, c⟩
    · subst t
      have := h.length_eq
      simp [labels, hn] at this
    · obtain ⟨u, hu, cu⟩ := ih v (hv.symm.trans h).cons_inv
      exact ⟨u, hu, by rw [total]; omega⟩

-- Monotone rectilinear routes. A step costs the length of the L-shaped
-- path. Forks may coincide and terminals may sit at a fork.
inductive Route : Pt → List Pt → Nat → Prop where
  | stop (p) : Route p [p] 0
  | step {p q l n} : sw p q → Route q l n → Route p l (height q - height p + n)
  | split {p l r n m} : Route p l n → Route p r m → Route p (l ++ r) (n + m)

def length : Tree → Nat
  | tip p => height p
  | fork l r => length l + length r - height (meet (root l) (root r))

theorem branch (l r : Tree) :
    sw (root (fork l r)) (root l) ∧ sw (root (fork l r)) (root r) := by
  simp [sw, root, meet]; omega

theorem height_le {p q : Pt} (h : sw p q) : height p ≤ height q := by
  unfold height; unfold sw at h; omega

theorem stem (t : Tree) : height (root t) ≤ length t := by
  induction t with
  | tip => exact Nat.le_refl _
  | fork l r hl hr =>
    have a := height_le (branch l r).1
    have b := height_le (branch l r).2
    simp only [root, length] at *
    omega

theorem draw (t : Tree) (p : Pt) (h : sw p (root t)) :
    Route p (labels t) (length t - height p) := by
  induction t generalizing p with
  | tip q =>
    simpa [length, labels] using Route.step h (Route.stop q)
  | fork l r hl hr =>
    have a := (branch l r).1
    have b := (branch l r).2
    have d := Route.step h (Route.split (hl _ a) (hr _ b))
    have e := Nat.le_trans (height_le a) (stem l)
    have f := Nat.le_trans (height_le b) (stem r)
    have g := height_le h
    simp only [root, labels, length] at *
    rw [show length l + length r - height (meet (root l) (root r)) - height p =
          height (meet (root l) (root r)) - height p +
          (length l - height (meet (root l) (root r)) +
           (length r - height (meet (root l) (root r)))) by omega]
    exact d

theorem normalize {p : Pt} {l : List Pt} {n : Nat} (d : Route p l n) :
    ∃ t, labels t = l ∧ sw p (root t) ∧ length t ≤ height p + n := by
  induction d with
  | stop p => exact ⟨tip p, rfl, by simp [sw, root], by simp [length]⟩
  | step h _ ih =>
    obtain ⟨t, ht, hs, hn⟩ := ih
    have := height_le h
    exact ⟨t, ht, by unfold sw at *; omega, by omega⟩
  | @split p _ _ _ _ _ _ hl hr =>
    obtain ⟨l, rfl, a, b⟩ := hl
    obtain ⟨r, rfl, c, d⟩ := hr
    have h : sw p (root (fork l r)) :=
      (by simp only [sw, root, meet] at *; omega)
    have := height_le h
    refine ⟨fork l r, rfl, h, ?_⟩
    simp only [root, length] at *
    omega
end Fan
