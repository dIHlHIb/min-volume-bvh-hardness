import Fan
namespace Fan
open Tree

def scaleBase (n U : Nat) := (n+1)*((2*U+1)*(2*U+1))+4
def bound (n U : Nat) := (n-1)*(2*U*(2*U+1))
def inside (l : List Pt) (U : Nat) := ∀ p ∈ l, sw p (U,U)
def errorSum : Tree → Nat
  | tip _ => 0
  | fork l r => errorSum l + errorSum r + residual (meet (root l) (root r))

theorem gap (n U : Nat) : bound n U < 2 * scaleBase n U ∧ 2*U+1 < scaleBase n U := by
  have a := Nat.mul_le_mul (show n-1 ≤ n+1 by omega)
    (Nat.mul_le_mul_right (2*U+1) (show 2*U ≤ 2*U+1 by omega))
  have b := Nat.mul_le_mul (show 1 ≤ n+1 by omega)
    (Nat.mul_le_mul_right (2*U+1) (show 1 ≤ 2*U+1 by omega))
  simp only [Nat.one_mul] at b
  unfold bound scaleBase
  omega

theorem product (p : Pt) (M U : Nat) (hp : sw p (U,U)) (hm : 2*U+1 < M) :
    box M p + 2*M*height p = M*(M-1) + residual p := by
  simp only [sw] at hp
  have a : M - 2*p.1 + 2*p.1 = M := by omega
  have b : M - 1 - 2*p.2 + 2*p.2 = M-1 := by omega
  have c : M - 1 + 1 = M := by omega
  have d := congrArg (fun x => x * (M-1)) a
  have e := congrArg (fun x => (M-2*p.1) * x) b
  have f := congrArg (fun x => x * (2*p.2)) a
  have g := congrArg (fun x => 2*p.1 * x) c
  have i : 2*M*p.1 = 2*p.1*M := by ac_rfl
  have j : 2*M*p.2 = M*(2*p.2) := by ac_rfl
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at d e f g
  simp only [box, height, residual, Nat.mul_add, Nat.mul_one, i, j]
  omega

theorem internalCount (t : Tree) : 0 < (labels t).length := by
  induction t <;> simp only [labels, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem in_fork {l r : Tree} {U : Nat} (h : inside (labels (fork l r)) U) :
    inside (labels l) U ∧ inside (labels r) U :=
  ⟨fun p hp => h p (List.mem_append_left _ hp), fun p hp => h p (List.mem_append_right _ hp)⟩

theorem in_box {t : Tree} {U : Nat} (h : inside (labels t) U) : sw (root t) (U,U) := by
  induction t with
  | tip p => exact h p (by simp [labels])
  | fork l r hl _ =>
    have := hl (in_fork h).1
    simp only [root, meet, sw] at *; omega

theorem residualBound (t : Tree) (U : Nat) (h : inside (labels t) U) :
    errorSum t ≤ bound (labels t).length U := by
  induction t with
  | tip p => simp [errorSum]
  | fork l r hl hr =>
    have a := hl (in_fork h).1
    have b := hr (in_fork h).2
    have c := in_box h
    simp only [root, sw] at c
    have d : residual (meet (root l) (root r)) ≤ 2*U*(2*U+1) := by
      unfold residual
      apply Nat.mul_le_mul <;> omega
    have e := internalCount l
    have f := internalCount r
    unfold bound at *
    rw [labels, List.length_append, show (labels l).length + (labels r).length - 1 =
      ((labels l).length-1) + ((labels r).length-1) + 1 by omega,
      Nat.add_mul, Nat.add_mul, Nat.one_mul, errorSum]
    omega

-- Add 2MS to both sides so the formula also works if C is negative.
theorem identity (t : Tree) (M U : Nat) (h : inside (labels t) U) (hm : 2*U+1 < M) :
    cost M t + 2*M*total height (labels t) =
    total (box M) (labels t) + ((labels t).length-1)*(M*(M-1)) +
      2*M*length t + errorSum t := by
  induction t with
  | tip p => simp [cost, labels, total, length, errorSum]
  | fork l r hl hr =>
    have a := hl (in_fork h).1
    have b := hr (in_fork h).2
    have c := product _ M U (in_box h) hm
    have d := Nat.le_trans (height_le (branch l r).1) (stem l)
    have e := internalCount l
    have f := internalCount r
    have g := congrArg (fun x => 2*M*x)
      (show length (fork l r) + height (root (fork l r)) = length l + length r by
        simp only [length, root] at *; omega)
    simp only [root, Nat.mul_add] at c g
    rw [labels, total_add, total_add, List.length_append,
      show (labels l).length + (labels r).length - 1 =
      ((labels l).length-1) + ((labels r).length-1) + 1 by omega,
      Nat.add_mul, Nat.add_mul, Nat.one_mul, cost, errorSum, Nat.mul_add]
    omega

def fixed (l : List Pt) (M : Nat) :=
  3*total (box M) l + (l.length-1)*(M*(M-1))
def shifted (l : List Pt) (M : Nat) (t : Tree) := cost M t + 2*M*total height l

theorem expanded (t : Tree) (l : List Pt) (U M : Nat) (h : inside l U)
    (hm : 2*U+1 < M) (ht : (labels t).Perm l) :
    shifted l M (expand t) = fixed l M + 2*M*length t + errorSum t := by
  have a := identity t M U (fun p hp => h p (ht.mem_iff.mp hp)) hm
  rw [total_perm height ht, total_perm (box M) ht, ht.length_eq] at a
  rw [shifted, fixed, expand_cost, total_perm (box M) ht]
  omega

def reachable (l : List Pt) (K : Nat) :=
  ∃ order n, List.Perm order l ∧ Route (0,0) order n ∧ n ≤ K

def affordable (l : List Pt) (U K : Nat) :=
  let M := scaleBase l.length U
  ∃ t, (labels t).Perm (l ++ l) ∧ shifted l M t ≤ fixed l M + 2*M*K + bound l.length U

theorem forward {l : List Pt} {U K : Nat} (h : inside l U) (d : reachable l K) :
    affordable l U K := by
  obtain ⟨order, n, hp, hd, hn⟩ := d
  obtain ⟨t, ht, _, hl⟩ := normalize hd
  simp [height] at hl
  rw [← ht] at hp
  let M := scaleBase l.length U
  refine ⟨expand t, (expand_labels t).trans (hp.append hp), ?_⟩
  have e := residualBound t U (fun p hm => h p (hp.mem_iff.mp hm))
  rw [hp.length_eq] at e
  have a := Nat.mul_le_mul_left (2*M) (Nat.le_trans hl hn)
  rw [expanded t l U M h (gap _ _).2 hp]
  exact Nat.add_le_add (Nat.add_le_add_left a _) e

theorem lower {l : List Pt} {U : Nat} (h : inside l U) (hn : l ≠ [])
    (c : Tree) (hc : (labels c).Perm (l ++ l)) :
    let M := scaleBase l.length U
    ∃ n, reachable l n ∧ fixed l M + 2*M*n ≤ shifted l M c := by
  let M := scaleBase l.length U
  obtain ⟨t, ht, a⟩ := project M l l hn c hc
  have b := expanded t l U M h (gap _ _).2 ht
  have d := draw t (0,0) (by simp [sw])
  simp [height] at d
  refine ⟨length t, ⟨_, _, ht, d, Nat.le_refl _⟩, ?_⟩
  rw [shifted, expand_cost, total_perm (box M) ht] at b
  change fixed l M + 2*M*length t ≤ shifted l M c
  unfold shifted
  omega

theorem threshold (l : List Pt) (U K : Nat) (hn : l ≠ []) (h : inside l U) :
    reachable l K ↔ affordable l U K := by
  refine ⟨forward h, ?_⟩
  rintro ⟨c, hc, cb⟩
  obtain ⟨n, ⟨order, k, hp, hd, hk⟩, a⟩ := lower h hn c hc
  refine ⟨order, k, hp, hd, ?_⟩
  let M := scaleBase l.length U
  have b : bound l.length U < 2*M := (gap _ _).1
  change fixed l M + 2*M*n ≤ shifted l M c at a
  change shifted l M c ≤ fixed l M + 2*M*K + bound l.length U at cb
  by_cases hv : n ≤ K
  · omega
  · have d := Nat.mul_le_mul_left (2*M) (show K+1 ≤ n by omega)
    rw [Nat.mul_succ] at d
    omega

def leastRoute (l : List Pt) (L : Nat) := reachable l L ∧ ∀ k, reachable l k → L ≤ k
def cheapest (l : List Pt) (M : Nat) (c : Tree) :=
  (labels c).Perm (l ++ l) ∧ ∀ t, (labels t).Perm (l ++ l) → cost M c ≤ cost M t

theorem decoder (l : List Pt) (U L : Nat) (c : Tree) (hn : l ≠ []) (h : inside l U)
    (hl : leastRoute l L) (hc : cheapest l (scaleBase l.length U) c) :
    let M := scaleBase l.length U
    (shifted l M c - fixed l M) / (2*M) = L := by
  let M := scaleBase l.length U
  obtain ⟨t, ht, a⟩ := forward h hl.1
  obtain ⟨n, hd, b⟩ := lower h hn c hc.1
  have e := hc.2 t ht
  have f := Nat.mul_le_mul_left (2*M) (hl.2 n hd)
  have g := (gap l.length U).1
  dsimp only
  unfold M at *
  unfold shifted at *
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm L]; omega
  · rw [Nat.mul_comm (L+1), Nat.mul_succ]; omega
end Fan
