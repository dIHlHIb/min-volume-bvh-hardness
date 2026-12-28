import Mesh
import Continuous

namespace Fan

private theorem sumBound (f : Pt → Nat) (l : List Pt) (c : Nat)
    (h : ∀ p ∈ l, f p ≤ c) : total f l ≤ l.length*c := by
  induction l with
  | nil => simp [total]
  | cons p ps ih =>
    rw [total, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun x hx => h x (by simp [hx])) (h p (by simp))

theorem budgetBound (l : List Pt) (M U K : Nat) (hn : l ≠ []) (hl : inside l U)
    (hk : K ≤ total height l) (eq : M = scaleBase l.length U) :
    (budget l M U K).natAbs ≤ 80 * l.length * M^5 := by
  have hm : 2*U+1 < M := by rw [eq]; exact (gap _ _).2
  have hd : bound l.length U < 2*M := by rw [eq]; exact (gap _ _).1
  have ht : total height l ≤ l.length * M := by
    apply sumBound
    intro p h
    have := hl p h
    simp only [sw, height] at *
    omega
  have hbox : total (box M) l ≤ l.length * (M*M) := by
    apply sumBound
    intro p _
    unfold box
    exact Nat.mul_le_mul (by omega) (by omega)
  have hi : (l.length-1)*(M*(M-1)) ≤ l.length*(M*M) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
  have npos : 0 < l.length := by cases l <;> simp_all
  have sep : M ≤ l.length * (M*M) :=
    Nat.le_trans (Nat.le_mul_of_pos_right M (by omega)) (Nat.le_mul_of_pos_left _ npos)
  have heightCharge : 2*M*total height l ≤ 2*(l.length*(M*M)) := by
    rw [show 2*(l.length*(M*M)) = 2*M*(l.length*M) by ac_rfl]
    exact Nat.mul_le_mul_left _ ht
  have hk' := Nat.mul_le_mul_left (2*M) hk
  have hi' : fixed l M + 2*M*K + bound l.length U ≤ 10*(l.length*(M*M)) := by
    unfold fixed; omega
  have lo' : 2*M*total height l ≤ 10*(l.length*(M*M)) := by omega
  have expand : (2*M)^3*(10*(l.length*(M*M))) = 80*l.length*M^5 := by
    rw [Nat.mul_pow, show (80:Nat) = 2^3*10 by decide, show M^5 = M^3*(M*M) by
      rw [show (5:Nat) = 3+2 by decide, Nat.pow_add, Nat.pow_two]]
    ac_rfl
  have a := Nat.mul_le_mul_left ((2*M)^3) hi'
  have b := Nat.mul_le_mul_left ((2*M)^3) lo'
  rw [expand] at a b
  unfold budget
  omega

theorem volume_iff (l : List Pt) (U K : Nat) (f : Sep) :
    let M := scaleBase l.length U
    withinBudget l U K f ↔ volumeYes l M f (budget l M U K) := by
  simp only [withinBudget, volumeYes, budget]
  constructor <;> rintro ⟨t,h,b⟩ <;> exact ⟨t,h,by omega⟩

/-- An explicit choice of all separators, independent of the budget. -/
theorem quantitativeReduction : FanReduction := by
  intro l U K hn nd hl hk M
  obtain ⟨mesh,hq⟩ := buildFan_valid l hn nd hl (M := M) rfl
  refine ⟨buildFan M l, mesh, budgetBound l M U K hn hl hk rfl, ?_⟩
  intro A s
  exact (latticeEmbedded s l K hn nd).trans
    ((integerReduction l U K _ hn nd hl hq).trans (volume_iff l U K _))

def nodes : MeshTree → Nat
  | .leaf _ => 1
  | .node a b => nodes a + nodes b + 1

theorem witnessSize {t : MeshTree} {l : List Pt} (h : (order t).Perm (cells l)) :
    nodes t + 1 = 4*l.length := by
  have count : ∀ u, nodes u + 1 = 2*(order u).length := by
    intro u
    induction u with
    | leaf => rfl
    | node a b ha hb =>
      simp only [nodes, order, List.length_append]
      omega
  rw [count, h.length_eq]
  simp only [cells, List.length_append, List.length_map]
  omega

#print axioms quantitativeReduction
#print axioms witnessSize
end Fan
