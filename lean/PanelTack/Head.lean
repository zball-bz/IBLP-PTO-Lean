import PanelOne.Side

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! A single marked row can stand for the beginning of a longer
physical suffix. Only that first row is marked. -/
open Encodable History
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem initial_facts (A : World) : ∀ x y, initial A x y → normalize A x=x ∧ size A x≤size A y ∧
    ∀ i, 0 < i → i≤size A x → row A x i=row A y i := by
  apply Arith.transfer (P:=fun A => ∀ x y, initial A x y → normalize A x=x ∧ size A x≤size A y ∧
    ∀ i, 0 < i → i≤size A x → row A x i=row A y i)
  · route_form
  intro x y h
  have v := initial_std h
  refine ⟨?_,?_,?_⟩
  · rw [initial,take_std] at h
    exact (norm_std _).trans ((congrArg encode (congrArg History.diagram h |>.symm)).trans
      (by rw [diagram_encode];exact h))
  · rw [le_std,size_std,size_std];exact v.length_le
  intro i l b
  rw [lt_std] at l
  rw [le_std,size_std] at b
  rw [row_std,row_std,rowCode,rowCode]
  exact congrArg encode (IBLP.lineInitial v b l).symm

theorem initial_trans (A : World) : ∀ x y z, initial A x y → initial A y z → initial A x z := by
  apply Arith.transfer (P:=fun A => ∀ x y z, initial A x y → initial A y z → initial A x z)
  · route_form
  intro x y z h k
  have v := (initial_std h).trans (initial_std k)
  rw [initial,take_std,size_std,←List.prefix_iff_eq_take.mp v]
  exact (norm_std x).symm.trans ((initial_facts _ _ _ h).1)

theorem initial_append (A : World) : ∀ s r, normalize A s=s → initial A s (append A s r) := by
  apply Arith.transfer (P:=fun A => ∀ s r, normalize A s=s → initial A s (append A s r))
  · route_form
  intro s r h
  rw [norm_std] at h
  rw [initial,take_std,append_std,diagram_encode,size_std,List.take_left,h]

theorem take_initial (A : World) : ∀ x n, initial A (take A x n) x := by
  apply Arith.transfer (P:=fun A => ∀ x n, initial A (take A x n) x)
  · route_form
  intro x n
  rw [initial,take_std,size_std,take_std,diagram_encode]
  exact congrArg encode (List.prefix_iff_eq_take.mp (List.take_prefix _ _)).symm


def extend (A : World) (s x i n o h r : A.N) :=
  A.raw.pair x (A.raw.pair i (patch A (table A s) i (entry A n o h r)))
def put (A : World) (s x n o h r : A.N) :=
  normalizeBoard A (extend A s x (nxt A s) n o h r)
def addRow (A : World) (s x n o h r : A.N) :=
  put A s (append A (raw A s) x) n o h r
theorem extend_def {Γ : Context} {s x i n o h r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ i) (h3 : Term Γ n) (h4 : Term Γ o) (h5 : Term Γ h) (h6 : Term Γ r) :
    Term Γ (fun A ctx => extend A (s A ctx) (x A ctx) (i A ctx) (n A ctx) (o A ctx) (h A ctx) (r A ctx)) := by
  unfold extend
  route_form

theorem put_def {Γ : Context} {s x n o h r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ n) (h3 : Term Γ o) (h4 : Term Γ h) (h5 : Term Γ r) :
    Term Γ (fun A ctx => put A (s A ctx) (x A ctx) (n A ctx) (o A ctx) (h A ctx) (r A ctx)) := by
  unfold put
  route_form

theorem addRow_def {Γ : Context} {s x n o h r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ n) (h3 : Term Γ o) (h4 : Term Γ h) (h5 : Term Γ r) :
    Term Γ (fun A ctx => addRow A (s A ctx) (x A ctx) (n A ctx) (o A ctx) (h A ctx) (r A ctx)) := by
  unfold addRow
  route_form


structure Tack (A : World) (s t : A.N) : Prop where
  sub : initial A (raw A s) (raw A t)
  early : Agrees A s t (nxt A s)
  endAt : tip A t=nxt A s
  marked : ∀ i, on A t i → on A s i ∨ i=nxt A s
  last : edge A t (tip A s) (nxt A s)

theorem Tack_iff {A : World} {s t : A.N} : Tack A s t ↔
    (initial A (raw A s) (raw A t)) ∧
    (Agrees A s t (nxt A s)) ∧
    (tip A t=nxt A s) ∧
    (∀ i, on A t i → on A s i ∨ i=nxt A s) ∧
    (edge A t (tip A s) (nxt A s)) := by
  constructor
  · intro t;exact ⟨t.sub,t.early,t.endAt,t.marked,t.last⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Tack_def {Γ : Context} {s t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) :
    Def Γ (fun A ctx => Tack A (s A ctx) (t A ctx)) := by
  simp only [Tack_iff]
  route_form


theorem Stem.below (d : Stem A s) (m : on A s i) : i<nxt A s :=
  lt_succ.mpr (d.bounded _ m)

theorem old_marks (a : initial A (raw A s) x) :
    ∀ i, 0 < i → i<nxt A s → row A (raw A s) i=row A x i :=
  fun i p l => (initial_facts _ _ _ a).2.2 i p (lt_succ.mp l)

theorem entry_same {o h} :
    item A (extend A s x i n o h r) j=item A (fork A s i (entry A n o h r)) j := by
  simp only [item,table,extend,fork,A.raw.right_pair]

theorem endpoint_read {o h} :
    Endpoint A (extend A s x i n o h r) i n o h r :=
  (fork_slot ..).keep (same_entry entry_same.symm)

#print axioms Tack_def

end
end GapStudy.ThreeSort.Local.Arith.Moves
