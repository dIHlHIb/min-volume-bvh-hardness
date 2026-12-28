import Reduction
import Faces

/-! # Finite input and verification for the common-edge family

The verifier receives only integer labels, vertex lists, an integer budget and
a proposed tree. The origin belongs to every tetrahedron on the family. -/

namespace Fan

structure Instance where
  mesh : List (Cell × List Vertex)
  limit : Int

def fetch (c : Cell) : List (Cell × List Vertex) → List Vertex
  | [] => []
  | (key,vs) :: rest => if c = key then vs else fetch c rest

/-- One pass returns both the upper corner and the cost of the whole subtree. -/
def evaluate (I : Instance) : MeshTree → Vertex × Nat
  | .leaf c =>
    let v := (fetch c I.mesh).foldr join (0,0,0)
    (v,volume v)
  | .node a b =>
    let x := evaluate I a
    let y := evaluate I b
    let v := join x.1 y.1
    (v,x.2 + y.2 + volume v)

def verify (I : Instance) (t : MeshTree) : Bool :=
  decide ((order t).Perm (I.mesh.map Prod.fst)) && decide ((evaluate I t).2 ≤ I.limit)

def encode (l : List Pt) (U K : Nat) : Instance :=
  let M := scaleBase l.length U
  let f := buildFan M l
  ⟨(cells l).map (fun c => (c,corners M f c)), budget l M U K⟩

/-- Equivalence to an accepted certificate on a materialized mesh. -/
def EncodedReduction : Prop :=
  ∀ (l : List Pt) (U K : Nat), l ≠ [] → l.Nodup → inside l U → K ≤ total height l →
    let M := scaleBase l.length U
    let I := encode l U K
    fanMesh l M (buildFan M l) ∧ I.mesh.length = 2*l.length ∧
    (I.mesh.map Prod.fst).Nodup ∧ I.limit.natAbs ≤ 80*l.length*M^5 ∧
    (∀ row ∈ I.mesh, row.2.length = 4 ∧ ∀ v ∈ row.2,
      v.1 ≤ 2*M*M ∧ v.2.1 ≤ 2*M*M ∧ v.2.2 ≤ 2*M) ∧
    (∀ t, verify I t = true → nodes t + 1 = 4*l.length) ∧
    ∀ {A : Type} (s : Scale A), steiner s l K ↔ ∃ t, verify I t = true

private theorem keys (l : List Pt) (U K : Nat) :
    (encode l U K).mesh.map Prod.fst = cells l := by
  simp [encode,List.map_map,Function.comp_def]

private theorem fetch_map (c : Cell) (vs : Cell → List Vertex) (cs : List Cell)
    (h : c ∈ cs) : fetch c (cs.map fun j => (j,vs j)) = vs c := by
  induction cs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,fetch]
    split
    · rename_i he; rw [he]
    · rename_i ne; exact ih ((List.mem_cons.mp h).resolve_left ne)

theorem evaluate_correct (l : List Pt) (U K : Nat) (t : MeshTree) (h : order t ⊆ cells l) :
    let M := scaleBase l.length U
    let f := buildFan M l
    evaluate (encode l U K) t = (upper M f t,score M f t) := by
  induction t with
  | leaf c =>
    have hc : c ∈ cells l := h (by simp [order])
    simp only [evaluate,encode,fetch_map _ _ _ hc,upper,score]
  | node a b ha hb =>
    have x := ha (fun _ hm => h (List.mem_append_left _ hm))
    have y := hb (fun _ hm => h (List.mem_append_right _ hm))
    simp only [evaluate,x,y,score,upper]

theorem accepted_iff (l : List Pt) (U K : Nat) (t : MeshTree) :
    let M := scaleBase l.length U
    verify (encode l U K) t = true ↔
      (order t).Perm (cells l) ∧
      (score M (buildFan M l) t : Int) ≤ budget l M U K := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,keys]
  constructor
  · rintro ⟨hp,hc⟩
    rw [evaluate_correct l U K t hp.subset] at hc
    exact ⟨hp,hc⟩
  · rintro ⟨hp,hc⟩
    rw [evaluate_correct l U K t hp.subset]
    exact ⟨hp,hc⟩

theorem uniqueLabels {l : List Pt} (h : l.Nodup) : (cells l).Nodup := by
  induction l with
  | nil => simp [cells]
  | cons p ps ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp h
    have perm : (cells (p::ps)).Perm ((p,false) :: (p,true) :: cells ps) := by
      simp only [cells,List.map_cons,List.cons_append]
      exact .cons _ List.perm_middle
    apply List.Nodup.perm _ perm.symm
    rw [List.nodup_cons,List.nodup_cons]
    exact ⟨by simp [cells,hne], by simp [cells,hne], ih nd⟩

theorem encodedReduction : EncodedReduction := by
  intro l U K hn nd hl hk M I
  obtain ⟨mesh,sh⟩ := buildFan_valid l hn nd hl (M := M) rfl
  refine ⟨mesh,?_,?_,budgetBound l M U K hn hl hk rfl,?_,?_,?_⟩
  · simp only [I,encode,cells,List.length_map,List.length_append]; omega
  · unfold I; rw [keys]; exact uniqueLabels nd
  · intro row hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    obtain ⟨cs,perm,_,_,hb⟩ := mesh
    exact ⟨rfl,hb c (perm.mem_iff.mpr hc)⟩
  · intro t ht
    exact witnessSize ((accepted_iff l U K t).mp ht).1
  · intro A s
    have e := (latticeEmbedded s l K hn nd).trans
      ((integerReduction l U K _ hn nd hl sh).trans (volume_iff l U K _))
    exact e.trans (exists_congr fun t => (accepted_iff l U K t).symm)

#print axioms encodedReduction
end Fan
