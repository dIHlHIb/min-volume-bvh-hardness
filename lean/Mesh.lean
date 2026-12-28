import Statement

namespace Fan
variable {M U : Nat} {p q a b c : Pt}

theorem transCross (h : ccw a b) (k : ccw b c) : ccw a c := by
  unfold ccw at *
  have hb : 0 < b.1 := by
    by_cases e : b.1 = 0
    · simp [e] at k
    · omega
  have ha : 0 < a.1 := by
    by_cases e : a.1 = 0
    · simp [e] at h
    · omega
  apply Nat.lt_of_mul_lt_mul_right (a := b.1)
  calc _ = a.2*b.1*c.1 := by ac_rfl
    _ ≤ a.1*b.2*c.1 := Nat.mul_le_mul_right _ (Nat.le_of_lt h)
    _ = b.2*c.1*a.1 := by ac_rfl
    _ < b.1*c.2*a.1 := Nat.mul_lt_mul_of_pos_right k ha
    _ = _ := by ac_rfl

-- A positive denominator on every input makes sorting total even off the grid.
def denom (M : Nat) (p : Pt) := max 1 (tipXY M p).1
def before (M : Nat) (p q : Pt) :=
  decide ((tipXY M p).2 * denom M q ≤ denom M p * (tipXY M q).2)

def sortedTips (M : Nat) (l : List Pt) := l.mergeSort (before M)

theorem sorted {n : Nat} {l : List Pt} (nd : l.Nodup) (hl : inside l U)
    (eq : M = scaleBase n U) :
    (sortedTips M l).Pairwise (fun p q => ccw (tipXY M p) (tipXY M q)) := by
  have trans : ∀ p q r, before M p q → before M q r → before M p r := by
    simp only [before, decide_eq_true_eq]
    intro p q r h k
    have d : 0 < denom M q := by unfold denom; omega
    apply Nat.le_of_mul_le_mul_right _ d
    calc _ = (tipXY M p).2 * denom M q * denom M r := by ac_rfl
      _ ≤ denom M p * (tipXY M q).2 * denom M r := Nat.mul_le_mul_right _ h
      _ = denom M p * ((tipXY M q).2 * denom M r) := by ac_rfl
      _ ≤ denom M p * (denom M q * (tipXY M r).2) := Nat.mul_le_mul_left _ k
      _ = _ := by ac_rfl
  have tot : ∀ p q, before M p q || before M q p := by
    simp only [before, Bool.or_eq_true, decide_eq_true_eq]
    intro p q
    rw [Nat.mul_comm (tipXY M q).2, Nat.mul_comm (denom M q)]
    omega
  have h := List.sorted_mergeSort (le := before M) trans tot l
  have perm := List.mergeSort_perm l (before M)
  apply (h.and (nd.perm perm.symm)).imp_of_mem
  intro p q hp hq hab
  have hp := hl p (perm.mem_iff.mp hp)
  have hq := hl q (perm.mem_iff.mp hq)
  have hm := (gap n U).2
  have hd : ∀ r, sw r (U,U) → denom M r = (tipXY M r).1 := by
    intro r hr
    unfold denom
    apply Nat.max_eq_right
    simp only [sw, tipXY] at *
    omega
  have hle := hab.1
  simp only [before, decide_eq_true_eq, hd _ hp, hd _ hq] at hle
  rw [eq] at hle ⊢
  rcases distinctRays n U hp hq hab.2 with e | e
  · exact e
  · unfold ccw at e
    rw [Nat.mul_comm (tipXY _ q).2, Nat.mul_comm (tipXY _ q).1] at e
    omega

def nextSep (M : Nat) (p : Pt) : List Pt → Pt
  | [] => (0, 2*M)
  | r :: _ => between M p r

def stitch (M : Nat) : Pt → List Pt → Sep
  | _, [] => fun _ _ => (0,0)
  | a, p :: ps => fun t side =>
    if t = p then (if side then nextSep M p ps else a)
    else stitch M (nextSep M p ps) ps t side

def walk : List Pt → List Cell
  | [] => []
  | p :: ps => (p,false) :: (p,true) :: walk ps

theorem walk_perm (l : List Pt) : (walk l).Perm (cells l) := by
  induction l with
  | nil => exact .refl _
  | cons p l ih =>
    simp only [walk, cells, List.map_cons, List.cons_append] at *
    exact .cons _ ((ih.cons _).trans List.perm_middle.symm)

private theorem scaledCross (hm : 0 < M) :
    (ccw a (tipXY M p) → ccw a (baseTip M p)) ∧
    (ccw (tipXY M p) a → ccw (baseTip M p) a) := by
  have d : 0 < 2*M := by omega
  simp only [baseTip, scaled, ccw, tipXY]
  constructor
  · intro h
    rw [Nat.mul_left_comm, Nat.mul_left_comm a.1]
    exact Nat.mul_lt_mul_of_pos_left h d
  · intro h
    rw [Nat.mul_assoc (2*M) _ a.1, Nat.mul_assoc (2*M) _ a.2]
    exact Nat.mul_lt_mul_of_pos_left h d

private theorem chainAux {l : List Pt} {f : Sep} (hm : 2*U+1 < M)
    (hl : inside l U) (nd : l.Nodup)
    (ord : l.Pairwise fun x y => ccw (tipXY M x) (tipXY M y))
    (start : ∀ p ps, l = p :: ps → ccw a (tipXY M p))
    (endpt : l = [] → a = (0,2*M)) (ha : sw a (2*M,2*M))
    (matchQ : ∀ x ∈ l, f x = stitch M a l x) :
    Chain M f a (walk l) (0,2*M) ∧ short l M f := by
  induction l generalizing a with
  | nil =>
    rw [endpt rfl]
    exact ⟨.nil _, by simp [short]⟩
  | cons p ps ih =>
    obtain ⟨hne, nd⟩ := List.nodup_cons.mp nd
    obtain ⟨hp,ord⟩ := List.pairwise_cons.mp ord
    let b := nextSep M p ps
    have hf : f p false = a ∧ f p true = b := by
      rw [matchQ _ (by simp)]; simp [stitch, b]
    have hb : sw b (2*M,2*M) := by
      cases ps with
      | nil => simp [b, nextSep, sw]
      | cons r rs => exact between_short M p r
    have step : ccw (tipXY M p) b := by
      cases ps with
      | nil =>
        have h := hl p (by simp)
        simp only [sw] at h
        simp only [b, nextSep, ccw, tipXY, Nat.mul_zero]
        exact Nat.mul_pos (by omega) (by omega)
      | cons r rs => exact (separate (hp r (by simp))).1
    have step' : ∀ r rs, ps = r :: rs → ccw b (tipXY M r) := by
      rintro r rs rfl
      exact (separate (hp r (by simp))).2
    have last : ps = [] → b = (0,2*M) := by intro e; simp [b, e, nextSep]
    have matchesTail : ∀ x ∈ ps, f x = stitch M b ps x := by
      intro x hx
      have ne : x ≠ p := by intro e; subst x; contradiction
      rw [matchQ _ (by simp [hx])]
      funext side
      simp [stitch, ne, b]
    obtain ⟨ch,sh⟩ := ih (fun x h => hl x (by simp [h])) nd ord step' last hb matchesTail
    constructor
    · have h1 : ccw (f p false) (baseTip M p) := by
        rw [hf.1]; exact (scaledCross (by omega)).1 (start p ps rfl)
      have h2 : ccw (baseTip M p) (f p true) := by
        rw [hf.2]; exact (scaledCross (by omega)).2 step
      rw [← hf.1, walk]
      rw [← hf.2] at ch
      exact .cons (c := (p,false)) h1 (.cons (c := (p,true)) h2 ch)
    · intro x hx side
      rcases List.mem_cons.mp hx with rfl | h
      · cases side <;> simp only [hf.1, hf.2] <;> assumption
      · exact sh x h side

theorem Chain.ordered {f : Sep} {cs : List Cell} (h : Chain M f a cs b) :
    (∀ d ∈ cs, a = leftRay M f d ∨ ccw a (leftRay M f d)) ∧
      cs.Pairwise (separated M f) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hm
    · exact .inl rfl
    rcases ih.1 d hm with e | k
    · exact .inr (e ▸ h)
    · exact .inr (transCross h k)

def buildFan (M : Nat) (l : List Pt) := stitch M (2*M,0) (sortedTips M l)

theorem buildFan_valid (l : List Pt) (hn : l ≠ []) (nd : l.Nodup) (hl : inside l U)
    (eq : M = scaleBase l.length U) :
    fanMesh l M (buildFan M l) ∧ short l M (buildFan M l) := by
  have hm : 2*U+1 < M := by rw [eq]; exact (gap _ _).2
  have perm : (sortedTips M l).Perm l := List.mergeSort_perm _ _
  have hs : inside (sortedTips M l) U := fun x h => hl x (perm.mem_iff.mp h)
  have start : ∀ p ps, sortedTips M l = p :: ps → ccw (2*M,0) (tipXY M p) := by
    intro p ps e
    have := hs p (by rw [e]; simp)
    simp only [sw] at this
    simp only [ccw, tipXY, Nat.zero_mul]
    exact Nat.mul_pos (by omega) (by omega)
  have last : sortedTips M l = [] → (2*M,0) = (0,2*M) := by
    intro e
    have h := perm.length_eq
    rw [e, List.length_nil] at h
    exact absurd (List.length_eq_zero_iff.mp h.symm) hn
  obtain ⟨ch,sh⟩ := chainAux (f := buildFan M l) hm hs (nd.perm perm.symm)
    (sorted nd hl eq) start last (by simp [sw]) (fun _ _ => rfl)
  have shortL : short l M (buildFan M l) := fun p hp => sh p (perm.mem_iff.mpr hp)
  have pc : (walk (sortedTips M l)).Perm (cells l) :=
    (walk_perm _).trans ((perm.map _).append (perm.map _))
  refine ⟨⟨_, pc, ch, ch.ordered.2, ?_⟩, shortL⟩
  intro c hc v hv
  have h : c.1 ∈ l := by
    have := pc.mem_iff.mp hc
    simp only [cells, List.mem_append, List.mem_map] at this
    rcases this with ⟨p,h,rfl⟩ | ⟨p,h,rfl⟩ <;> exact h
  have b := shortL _ h c.2
  have mb : 2*M ≤ 2*M*M := Nat.le_mul_of_pos_right _ (by omega)
  have b1 := Nat.mul_le_mul_left (2*M) (Nat.sub_le M (2*c.1.1))
  have b2 := Nat.mul_le_mul_left (2*M) (show M-1-2*c.1.2 ≤ M by omega)
  unfold sw at b
  simp only [corners, scaled, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp only <;> omega

#print axioms buildFan_valid
end Fan
