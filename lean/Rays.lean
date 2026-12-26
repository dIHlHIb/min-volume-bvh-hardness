import Cells
namespace Fan

def ccw (p q : Pt) : Prop := p.2 * q.1 < p.1 * q.2

theorem separate {p q : Pt} (h : ccw p q) :
    ccw p (p.1+q.1,p.2+q.2) ∧ ccw (p.1+q.1,p.2+q.2) q := by
  simp only [ccw, Nat.add_mul, Nat.mul_add] at *
  rw [Nat.mul_comm p.2 p.1, Nat.mul_comm q.2 q.1]
  omega

private theorem expandCross (M a b : Nat) (ha : a ≤ M) (hb : b ≤ M) :
    (M-a)*(M-b) + M*(a+b) = M*M + a*b := by
  have h := congrArg (fun z => (M-a)*z) (Nat.sub_add_cancel hb)
  have k := congrArg (fun z => z*b) (Nat.sub_add_cancel ha)
  have i := congrArg (fun z => z*M) (Nat.sub_add_cancel ha)
  simp only [Nat.mul_add, Nat.add_mul] at h k i ⊢
  rw [Nat.mul_comm a M] at i
  omega

private theorem offset (u v w z M : Nat) (hu : u ≤ M) (hv : v ≤ M) (hw : w ≤ M)
    (hz : z ≤ M) (ha : u*z < M) (hb : v*w < M)
    (h : (M-u)*(M-z) = (M-v)*(M-w)) : u+z = v+w ∧ u*z = v*w := by
  have i := expandCross M u z hu hz
  have j := expandCross M v w hv hw
  have e : u+z = v+w := by
    by_cases l : u+z < v+w
    · have d := Nat.mul_le_mul_left M (show u+z+1 ≤ v+w by omega)
      rw [Nat.mul_succ] at d
      omega
    by_cases g : v+w < u+z
    · have d := Nat.mul_le_mul_left M (show v+w+1 ≤ u+z by omega)
      rw [Nat.mul_succ] at d
      omega
    omega
  rw [e] at i
  exact ⟨e, by omega⟩

private theorem aligned (u v w z : Nat) (a : u+z = v+w) (b : u*z = v*w)
    (ne : u ≠ w) : u = v := by
  by_cases e : u < v
  · have j : z = w + (v-u) := by omega
    have i : v = u + (v-u) := by omega
    have f : u*(w+(v-u)) = (u+(v-u))*w := by rw [← j]; exact b.trans (congrArg (· * w) i)
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (v-u) w] at f
    exact False.elim (ne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < v-u) (by omega)))
  by_cases g : v < u
  · have j : w = z + (u-v) := by omega
    have i : u = v + (u-v) := by omega
    have f : v*(z+(u-v)) = (v+(u-v))*z := by rw [← j]; exact b.symm.trans (congrArg (· * z) i)
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (u-v) z] at f
    have : v = z := Nat.eq_of_mul_eq_mul_right (by omega : 0 < u-v) (by omega)
    omega
  omega

theorem distinctRays {p q : Pt} (n U : Nat) (hp : sw p (U,U)) (hq : sw q (U,U))
    (ne : p ≠ q) :
    let M := scaleBase n U
    ccw (tipXY M p) (tipXY M q) ∨ ccw (tipXY M q) (tipXY M p) := by
  let M := scaleBase n U
  have hm : 2*U+1 < M := (gap n U).2
  have hl : 2*U*(1+2*U) < M := by
    have := Nat.mul_le_mul (show 1 ≤ n+1 by omega)
      (Nat.mul_le_mul (show 2*U ≤ 2*U+1 by omega) (show 1+2*U ≤ 2*U+1 by omega))
    rw [Nat.one_mul] at this
    unfold M scaleBase
    omega
  simp only [sw] at hp hq
  have a : 2*p.1*(1+2*q.2) < M := Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) hl
  have b : 2*q.1*(1+2*p.2) < M := Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) hl
  have e : (M-2*p.1)*(M-(1+2*q.2)) ≠ (M-2*q.1)*(M-(1+2*p.2)) := by
    intro h
    obtain ⟨i,j⟩ := offset _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) a b h
    have := aligned _ _ _ _ i j (by omega)
    exact ne (Prod.ext (by omega) (by omega))
  rw [← Nat.sub_sub, ← Nat.sub_sub] at e
  simp only [ccw, tipXY]
  rw [Nat.mul_comm (scaleBase n U - 1 - 2*p.2), Nat.mul_comm (scaleBase n U - 1 - 2*q.2)]
  unfold M at e
  omega

#print axioms distinctRays
#print axioms separate
end Fan
