import ZThree.Products

/-! Graphs of the identity and the two projections. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {S : Space D}
    {x y z v : Obj D}

noncomputable section

theorem form_id (a : Inside S x) :
    ∃ u, Inside S.next.next.next u ∧ ∀ w, mem w u ↔ ∃ i, mem i x ∧ w=pair i i := by
  obtain ⟨u,d,h⟩ := realize (p:=Clause.identity) (Adequate.basis _ (by decide)) a.next.next a.next.next
  refine ⟨u,d,fun z => (h _).trans ?_⟩
  simp only [Clause.identity,On]
  have q (i) (e : Inside S.next.next z) (l : Inside S.next.next i) :
      On S.next.next (update (values z x x) 3 i) (Clause.pair 0 3 3) ↔ z=pair i i := by
    rw [on_pair _ _ _ (by exact e) (by exact l) (by exact l)]
    exact pair_iff _ _ _
  constructor
  · rintro ⟨e,i,l,p,r⟩
    exact ⟨i,p,(q _ e l).mp r⟩
  rintro ⟨i,p,rfl⟩
  have l := a.down p
  have e := l.pair_next l
  exact ⟨e,i,l.next.next,p,(q _ e l.next.next).mpr rfl⟩

theorem identity (x : Obj D) : ∃ u, ∀ w, mem w u ↔ ∃ i, mem i x ∧ w=pair i i := by
  obtain ⟨S,a,rfl⟩ := rep x
  obtain ⟨_,_,h⟩ := form_id (S:=S) (x:=place S a) ⟨_,rfl⟩
  exact ⟨_,h⟩

def coord (s : Bool) (x y : Obj D) := if s then x else y

theorem form_projection (s : Bool) (a : Inside S x) (b : Inside S y) :
    ∃ u, Inside S.next.next.next.next.next u ∧
      ∀ z, mem z u ↔ ∃ i j, mem i x ∧ mem j y ∧ z=pair (pair i j) (coord s i j) := by
  let p := if s then Clause.fst else Clause.snd
  have g : p ∈ D.ops := Adequate.basis _ (by cases s <;> decide)
  let T := S.next.next.next.next
  obtain ⟨u,d,h⟩ := realize g a.next.next.next.next b.next.next.next.next
  refine ⟨u,d,fun z => (h _).trans ?_⟩
  let body (i j r : Obj D) := update (update (update (values z x y) 3 i) 4 j) 5 r
  let last := if s then 3 else 4
  have form : p = Clause.ex 3 (.ex 4 (.ex 5 (.and (.mem 3 1) (.and (.mem 4 2)
      (.and (Clause.pair 5 3 4) (Clause.pair 0 5 last)))))) := by cases s <;> rfl
  have q (i j r : Obj D) (e : Inside T z) (l : Inside T i) (m : Inside T j) (n : Inside T r) :
      (On T (body i j r) (Clause.pair 5 3 4) ∧ On T (body i j r) (Clause.pair 0 5 last)) ↔
        r=pair i j ∧ z=pair r (coord s i j) := by
    cases s <;>
      rw [on_pair _ _ _ (by exact n) (by exact l) (by exact m),
        on_pair _ _ _ (by exact e) (by exact n) (by first | exact l | exact m)]
    all_goals exact and_congr (pair_iff _ _ _) (pair_iff _ _ _)
  rw [form]
  simp only [On]
  constructor
  · rintro ⟨e,i,l,j,m,r,n,v,w,k⟩
    obtain ⟨eq,f⟩ := (q i j r e l m n).mp k
    exact ⟨i,j,v,w,by rw [←eq];exact f⟩
  rintro ⟨i,j,v,w,rfl⟩
  have l := a.down v
  have m := b.down w
  have r := l.pair_next m
  have e : Inside T (pair (pair i j) (coord s i j)) := by
    cases s
    · exact r.pair_next m.next.next
    exact r.pair_next l.next.next
  have a' := l.next.next.next.next
  have b' := m.next.next.next.next
  exact ⟨e,i,a',j,b',_,r.next.next,v,w,
    (q i j _ e a' b' r.next.next).mpr ⟨rfl,rfl⟩⟩

theorem projection (s : Bool) (x y : Obj D) :
    ∃ u, ∀ z, mem z u ↔ ∃ i j, mem i x ∧ mem j y ∧ z=pair (pair i j) (coord s i j) := by
  obtain ⟨_,a,b⟩ := two x y
  obtain ⟨_,_,k⟩ := form_projection s a b
  exact ⟨_,k⟩

end
#print axioms identity
#print axioms projection
end GapStudy.ThreeSort.Local.Obj
