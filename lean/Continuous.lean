import Statement

namespace Fan
variable {A : Type} (s : Scale A)

def under (p : A × A) (q : Pt) : Prop :=
  s.le p.1 (s.num q.1) ∧ s.le p.2 (s.num q.2)

private theorem atMin {a : A} {b c : Nat} (hb : s.le a (s.num b)) (hc : s.le a (s.num c)) :
    s.le a (s.num (min b c)) := by
  by_cases h : b ≤ c
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right (by omega)]

private theorem combine {p a b : A} {l r m : Nat} (hl : m ≤ l)
    (hp : s.le p (s.num m)) (ha : s.le (s.num l) (s.add p a))
    (hb : s.le (s.num r) (s.add p b)) :
    s.le (s.num (l+r-m)) (s.add p (s.add a b)) := by
  apply s.cancel (c := s.num m)
  rw [← s.embed, Nat.sub_add_cancel (by omega), s.embed]
  refine s.trans (s.plus ha hb) ?_
  rw [s.comm p b, ← s.assoc (s.add p a) b p, s.assoc p a b]
  exact s.plus (s.refl _) hp

/-- Normalize an embedded branching without assuming any integrality at Steiner points. -/
theorem normalizeEmbedded {p l t} (h : Embedded s p l t) :
    ∃ T, labels T = l ∧ under s p (root T) ∧
      s.le (s.num (length T)) (s.add (altitude s p) t) := by
  induction h with
  | stop p =>
    refine ⟨.tip p, rfl, ⟨s.refl _, s.refl _⟩, ?_⟩
    simp only [length, height, point, altitude, s.zero, s.embed]
    exact s.refl _
  | move hx hy hd _ ih =>
    obtain ⟨T, ht, ⟨ha,hb⟩, hn⟩ := ih
    refine ⟨T, ht, ⟨s.trans hx ha, s.trans hy hb⟩, ?_⟩
    rwa [← s.assoc, hd]
  | @fork p l r a b _ _ ih jh =>
    obtain ⟨L, rfl, ⟨hl,hl'⟩, ha⟩ := ih
    obtain ⟨R, rfl, ⟨hr,hr'⟩, hb⟩ := jh
    have h : under s p (root (.fork L R)) := ⟨atMin s hl hr, atMin s hl' hr'⟩
    have hle := Nat.le_trans (height_le (branch L R).1) (stem L)
    refine ⟨.fork L R, rfl, h, combine s hle ?_ ha hb⟩
    rw [height, s.embed]
    exact s.plus h.1 h.2

theorem embedRoute {p l n} (h : Route p l n) :
    Embedded s (point s p) l (s.num n) := by
  induction h with
  | stop p => exact .stop p
  | @step p q l n h _ ih =>
    rw [s.embed]
    refine Embedded.move (q := point s q) ((s.compare _ _).mpr h.1) ((s.compare _ _).mpr h.2) ?_ ih
    simp only [altitude, point, ← s.embed, height]
    have := height_le h
    unfold height at this
    rw [Nat.add_sub_of_le this]
  | split _ _ ih jh => rw [s.embed]; exact .fork ih jh

theorem latticeEmbedded (l : List Pt) (K : Nat) (hn : l ≠ []) (nd : l.Nodup) :
    steiner s l K ↔ network l K := by
  rw [lattice l K hn nd]
  constructor
  · rintro ⟨o,t,ho,he,hk⟩
    obtain ⟨T, ht, _, hl⟩ := normalizeEmbedded s he
    have eq : altitude s (point s (0,0)) = s.num 0 := s.zero _
    rw [eq, s.comm, s.zero] at hl
    have hb := (s.compare _ _).mp (s.trans hl hk)
    exact ⟨labels T, _, ht.symm ▸ ho, draw T (0,0) (by simp [sw]), Nat.le_trans (Nat.sub_le _ _) hb⟩
  · rintro ⟨o,n,ho,hr,hk⟩
    exact ⟨o, s.num n, ho, embedRoute s hr, (s.compare _ _).mpr hk⟩

#print axioms latticeEmbedded
end Fan
