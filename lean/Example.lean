import Cells
namespace Fan

-- A grid that uses every step to reach one vertex cannot contain
-- two different vertices at the same level.
theorem tall {v : List Pt} (h : Grid v) :
    (∀ p ∈ v, height p < v.length) ∧
    (∀ p ∈ v, height p + 1 = v.length →
      ∀ a ∈ v, ∀ b ∈ v, height a = height b → a = b) := by
  induction h with
  | origin => simp [height]
  | @add l p q _ hp _ he _ ih =>
    have g := ih.1 p hp
    constructor
    · intro x hx
      rw [List.length_cons]
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · have := ih.1 _ h; omega
    · intro x hx ha a h₁ b h₂ hab
      rw [List.length_cons] at ha
      have e : height p + 1 = l.length := by
        rcases List.mem_cons.mp hx with rfl | h
        · omega
        · have := ih.1 _ h; omega
      rcases List.mem_cons.mp h₁ with rfl | ha₁ <;> rcases List.mem_cons.mp h₂ with rfl | ha₂
      · rfl
      · have := ih.1 _ ha₂; omega
      · have := ih.1 _ ha₁; omega
      · exact ih.2 p hp e a ha₁ b ha₂ hab

def below (t : Tree) := ∀ p ∈ labels t, p.2 ≤ p.1

-- On or below the diagonal, 2a(1+2b) ≥ 2(a+b).
theorem diagonal (t : Tree) (h : below t) :
    (root t).2 ≤ (root t).1 ∧ 2*total height (labels t) ≤ errorSum t + 2*length t := by
  induction t with
  | tip p => exact ⟨h p (by simp [labels]), by simp [total, labels, length, errorSum]⟩
  | fork l r hl hr =>
    obtain ⟨a,b⟩ := hl (fun p hp => h p (List.mem_append_left _ hp))
    obtain ⟨c,d⟩ := hr (fun p hp => h p (List.mem_append_right _ hp))
    let p := meet (root l) (root r)
    have e : p.2 ≤ p.1 := by unfold p meet; dsimp; omega
    have f : 2*height p ≤ residual p := by
      simp only [residual, height, Nat.mul_add, Nat.mul_one]
      by_cases he : p.1 = 0
      · omega
      · have := Nat.le_mul_of_pos_left (2*p.2) (show 0 < 2*p.1 by omega)
        omega
    refine ⟨e, ?_⟩
    simp only [labels, length, total_add, errorSum]
    unfold p at f
    omega

def A : Pt := (0,0)
def B : Pt := (1,1)
def C : Pt := (2,0)
def D : Pt := (2,2)
def sample := [A,B,C,D]
open Tree
def hierarchy := fork (tip A) (fork (tip B) (fork (tip C) (tip D)))

-- Increasing slopes D,B,A,C.
def rays (p : Pt) (right : Bool) : Pt :=
  if p = D then (if right then between 129 D B else (258,0))
  else if p = B then (if right then between 129 B A else between 129 D B)
  else if p = A then (if right then between 129 A C else between 129 B A)
  else if right then (0,258) else between 129 A C

theorem valid : sample ≠ [] ∧ sample.Nodup ∧ inside sample 2 ∧ short sample 129 rays := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro p hp
    simp only [sample, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> unfold sw <;> decide
  · intro p hp b
    simp only [sample, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> cases b <;> unfold sw <;> decide

theorem sampleRoute : leastRoute sample 5 := by
  constructor
  · have d := draw hierarchy (0,0) (by simp [sw])
    exact ⟨_, _, List.Perm.refl _, d, by decide⟩
  · intro k hk
    obtain ⟨v, hv, hs, he⟩ := (lattice sample k valid.1 valid.2.1).mpr hk
    have hd : D ∈ v := hs (by decide)
    have a := (tall hv).1 _ hd
    have b : height D = 4 := by decide
    by_cases h : 5 ≤ k
    · exact h
    · have eq := (tall hv).2 D hd (by omega) B (hs (by decide)) C (hs (by decide)) (by decide)
      exact False.elim ((by decide : B ≠ C) eq)

theorem sampleOptimal : cheapest sample 129 (expand hierarchy) := by
  refine ⟨expand_labels hierarchy, ?_⟩
  intro t ht
  obtain ⟨u, hu, hc⟩ := project 129 sample sample valid.1 t ht
  have h := expanded u sample 2 129 valid.2.2.1 (by decide) hu
  have e : below u := by
    intro p hp
    have a := hu.mem_iff.mp hp
    simp only [sample, List.mem_cons, List.not_mem_nil, or_false] at a
    rcases a with rfl|rfl|rfl|rfl <;> decide
  have g := (diagonal u e).2
  rw [total_perm height hu] at g
  have d := draw u (0,0) (by simp [sw])
  have f := sampleRoute.2 (length u) ⟨_, _, hu, d, Nat.sub_le _ _⟩
  rw [shifted, expand_cost, total_perm (box 129) hu] at h
  have s : total height sample = 8 := by decide
  have k : fixed sample 129 = 241578 := by decide
  have m : cost 129 (expand hierarchy) = 240810 := by decide
  omega

theorem sampleBoundary : ¬ withinBudget sample 2 4 rays ∧ withinBudget sample 2 5 rays := by
  have h (k) := integerReduction sample 2 k rays valid.1 valid.2.1 valid.2.2.1 valid.2.2.2
  have hh (k) : withinBudget sample 2 k rays ↔ reachable sample k :=
    (h k).symm.trans (lattice sample k valid.1 valid.2.1)
  simp only [hh]
  exact ⟨fun a => by have := sampleRoute.2 _ a; omega, sampleRoute.1⟩

theorem sampleScore : score 129 rays (twins hierarchy) = 4135553424720 := by decide

#print axioms project
#print axioms expand_cost
#print axioms lattice
#print axioms identity
#print axioms residualBound
#print axioms threshold
#print axioms decoder
#print axioms reduction
#print axioms scaled_score
#print axioms integerReduction
#print axioms valid
#print axioms sampleOptimal
#print axioms sampleBoundary
#print axioms sampleScore
end Fan
