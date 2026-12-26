import Gap
namespace Fan

-- A topological listing, newest first. Each added lattice point has
-- a west or south predecessor. Cost is one per addition.
inductive Grid : List Pt → Prop where
  | origin : Grid [(0,0)]
  | add {l p q} : Grid l → p ∈ l → sw p q → height q = height p + 1 →
      q ∉ l → Grid (q :: l)

def network (l : List Pt) (K : Nat) :=
  ∃ v, Grid v ∧ l ⊆ v ∧ v.length ≤ K+1

theorem line {v : List Pt} (hv : Grid v) {p q : Pt} (hp : p ∈ v) (h : sw p q) :
    ∃ w, Grid w ∧ v ⊆ w ∧ q ∈ w ∧ w.length ≤ v.length + (height q - height p) := by
  by_cases hm : q ∈ v
  · exact ⟨v, hv, List.Subset.refl _, hm, by omega⟩
  have ne : p ≠ q := by intro e; exact hm (e ▸ hp)
  obtain ⟨r, hr, hs, he⟩ : ∃ r, sw p r ∧ sw r q ∧ height q = height r + 1 := by
    by_cases hx : p.1 < q.1
    · exact ⟨(q.1-1,q.2), by simp only [sw, height] at *; omega⟩
    · have hy : p.2 < q.2 := by
        unfold sw at h
        apply Classical.byContradiction
        intro a
        exact ne (Prod.ext (by omega) (by omega))
      exact ⟨(q.1,q.2-1), by simp only [sw, height] at *; omega⟩
  have hh := height_le hr
  obtain ⟨w, hw, hsub, hmem, hlen⟩ := line hv hp hr
  by_cases hq : q ∈ w
  · exact ⟨w, hw, hsub, hq, by omega⟩
  · exact ⟨q :: w, .add hw hmem hs he hq, fun _ a => List.mem_cons_of_mem _ (hsub a),
      by simp, by simp only [List.length_cons]; omega⟩
termination_by height q - height p
decreasing_by omega

theorem embed {p : Pt} {l : List Pt} {n : Nat} (d : Route p l n)
    {v : List Pt} (hv : Grid v) (hp : p ∈ v) :
    ∃ w, Grid w ∧ v ⊆ w ∧ l ⊆ w ∧ w.length ≤ v.length + n := by
  induction d generalizing v with
  | stop p => exact ⟨v, hv, List.Subset.refl _, by simpa, by omega⟩
  | step h _ ih =>
    obtain ⟨r, hr, hs, hm, he⟩ := line hv hp h
    obtain ⟨w, hw, ha, hb, hc⟩ := ih hr hm
    exact ⟨w, hw, fun _ a => ha (hs a), hb, by omega⟩
  | split _ _ hl hr =>
    obtain ⟨r, hg, hs, hm, he⟩ := hl hv hp
    obtain ⟨w, hw, ha, hb, hc⟩ := hr hg (hs hp)
    refine ⟨w, hw, fun _ a => ha (hs a), ?_, by omega⟩
    intro x h
    exact (List.mem_append.mp h).elim (fun a => ha (hm a)) (fun b => hb b)

theorem graft {p q r : Pt} {l : List Pt} {n : Nat} (d : Route r l n)
    (hp : p ∈ l) (hs : sw p q) (he : height q = height p + 1) :
    ∃ o, List.Perm o (q :: l) ∧ Route r o (n+1) := by
  induction d with
  | stop a =>
    simp at hp
    subst a
    have h := Route.split (Route.step hs (Route.stop q)) (Route.stop p)
    exact ⟨_, .refl _, by simpa [show height q - height p = 1 by omega] using h⟩
  | step h _ ih =>
    obtain ⟨o, ho, hd⟩ := ih hp
    exact ⟨o, ho, by rw [Nat.add_assoc]; exact .step h hd⟩
  | @split _ l r n m a b hl hr =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨o, ho, hd⟩ := hl hp
      exact ⟨o ++ r, ho.append_right r, by rw [show n + m + 1 = n + 1 + m by omega]; exact .split hd b⟩
    · obtain ⟨o, ho, hd⟩ := hr hp
      exact ⟨l ++ o, (ho.append_left l).trans List.perm_middle,
        by rw [Nat.add_assoc]; exact .split a hd⟩

theorem spanning {v : List Pt} (hv : Grid v) :
    v.Nodup ∧ ∃ o n, List.Perm o v ∧ Route (0,0) o n ∧ v.length = n+1 := by
  induction hv with
  | origin => exact ⟨by simp, _, _, .refl _, .stop _, rfl⟩
  | add _ hp hs he hn ih =>
    obtain ⟨nd, o, n, ho, hd, hl⟩ := ih
    obtain ⟨r, hr, hg⟩ := graft hd (ho.mem_iff.mpr hp) hs he
    exact ⟨List.nodup_cons.mpr ⟨hn, nd⟩, r, n+1, hr.trans (ho.cons _), hg, by simp [hl]⟩

theorem trim {p : Pt} {l : List Pt} {n : Nat} (d : Route p l n)
    (f : Pt → Bool) (hn : l.filter f ≠ []) :
    ∃ k, Route p (l.filter f) k ∧ k ≤ n := by
  induction d with
  | stop a =>
    rw [List.filter_cons] at hn ⊢
    split at hn <;> simp_all only [List.filter_nil, ↓reduceIte, ne_eq, not_true_eq_false]
    exact ⟨0, Route.stop a, Nat.le_refl _⟩
  | step h _ ih =>
    obtain ⟨k, hk, he⟩ := ih hn
    exact ⟨_, .step h hk, by omega⟩
  | @split _ l r _ _ _ _ hl hr =>
    rw [List.filter_append] at hn ⊢
    by_cases a : l.filter f = []
    · rw [a, List.nil_append] at hn ⊢
      obtain ⟨k, hk, he⟩ := hr hn
      exact ⟨k, hk, by omega⟩
    obtain ⟨k, hk, he⟩ := hl a
    by_cases b : r.filter f = []
    · rw [b, List.append_nil]
      exact ⟨k, hk, by omega⟩
    obtain ⟨j, hj, hf⟩ := hr b
    exact ⟨_, .split hk hj, by omega⟩

theorem same {l r : List Pt} (hl : l.Nodup) (hr : r.Nodup)
    (h : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact .nil
    | cons x xs => have := h x; simp at this
  | cons a l ih =>
    have p := List.perm_cons_erase ((h a).mp (by simp))
    obtain ⟨n, m⟩ := List.nodup_cons.mp hl
    obtain ⟨u, v⟩ := List.nodup_cons.mp (hr.perm p)
    refine List.Perm.trans (List.Perm.cons a (ih m v ?_)) p.symm
    intro x
    by_cases e : x = a
    · subst x; simp [n,u]
    · simpa [e] using (h x).trans p.mem_iff

theorem lattice (l : List Pt) (K : Nat) (hn : l ≠ []) (nd : l.Nodup) :
    network l K ↔ reachable l K := by
  constructor
  · rintro ⟨v, hv, sub, hlen⟩
    obtain ⟨nv, o, n, ho, hd, he⟩ := spanning hv
    let f := fun x => decide (x ∈ l)
    have perm : (o.filter f).Perm l := by
      apply same (List.Nodup.sublist List.filter_sublist (nv.perm ho.symm)) nd
      intro x
      simp only [List.mem_filter, f, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨ho.mem_iff.mpr (sub h), h⟩⟩
    have ne : o.filter f ≠ [] := by
      intro e
      have := perm.length_eq
      rw [e, List.length_nil] at this
      exact hn (List.length_eq_zero_iff.mp this.symm)
    obtain ⟨k, hk, hb⟩ := trim hd f ne
    exact ⟨_, k, perm, hk, by omega⟩
  · rintro ⟨o, n, ho, hd, he⟩
    obtain ⟨w, hw, _, hs, hg⟩ := embed hd Grid.origin (by simp)
    exact ⟨w, hw, fun _ a => hs (ho.mem_iff.mpr a), by simp at hg; omega⟩

theorem reduction (l : List Pt) (U K : Nat) (hn : l ≠ []) (nd : l.Nodup)
    (h : inside l U) : network l K ↔ affordable l U K :=
  (lattice l K hn nd).trans (threshold l U K hn h)
end Fan
