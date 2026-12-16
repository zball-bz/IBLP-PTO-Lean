import PanelOne.Line
import PanelCut.Predicates

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable IBLP IBLP.WF030
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
structure Usual (A : World) (s r : A.N) : Prop where
  literal : Literal A r
  reach : Reach A (append A (raw A s) r)
  cut : on A s (pivot A r)
  first : on A s (minPt A r)
  domain : ∀ i, on A s i → CanSend A r i
  quiet : shut A s (minPt A r) (pivot A r)
  marked : ∀ i, on A s i → minPt A r ≤ i → i<pivot A r → hot A s i → GoodStar A (block A s r 0) i

theorem Usual_iff {A : World} {s r : A.N} : Usual A s r ↔
    (Literal A r) ∧
    (Reach A (append A (raw A s) r)) ∧
    (on A s (pivot A r)) ∧
    (on A s (minPt A r)) ∧
    (∀ i, on A s i → CanSend A r i) ∧
    (shut A s (minPt A r) (pivot A r)) ∧
    (∀ i, on A s i → minPt A r ≤ i → i<pivot A r → hot A s i → GoodStar A (block A s r 0) i) := by
  constructor
  · intro t;exact ⟨t.literal,t.reach,t.cut,t.first,t.domain,t.quiet,t.marked⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6⟩

theorem Usual_def {Γ : Context} {s r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) :
    Def Γ (fun A ctx => Usual A (s A ctx) (r A ctx)) := by
  simp only [Usual_iff]
  route_form

def Previous (A : World) (s r n t : A.N) :=
  (n=0 ∧ t=s) ∨ ∃ m, n=m+1 ∧ Reply A s (block A s r m) t
theorem Previous_def {Γ : Context} {s r n t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) (h2 : Term Γ n) (h3 : Term Γ t) :
    Def Γ (fun A ctx => Previous A (s A ctx) (r A ctx) (n A ctx) (t A ctx)) := by
  unfold Previous
  route_form


open scoped Classical in
def prev (A : World) (k i : A.N) :=
  if copies A k=0 then i else φ A (A.raw.pair (X A k) (copies A k-1)) i

theorem prev_def : DefBinary prev := by
  intro Γ k i b c
  unfold prev
  apply if_def
  all_goals route_form

theorem prev_zero (A : World) (s r i : A.N) : prev A (block A s r 0) i=i := by
  rw [prev,block_M,if_pos rfl]
theorem prev_next (A : World) (s r n i : A.N) :
    prev A (block A s r (n+1)) i=φ A (block A s r n) i := by
  have p : 0<n+1 := (zero_bound _ _).trans_lt (lt_succ.mpr le_rfl)
  rw [prev,block_M,if_neg p.ne',block_X,add_tsub_cancel_right]

theorem block_const (A : World) : ∀ s r n m i,
    change A (block A s r n) i=change A (block A s r m) i := by
  apply Arith.transfer (P:=fun A => ∀ s r n m i,
    change A (block A s r n) i=change A (block A s r m) i)
  · route_form
  intro s r n m i
  rw [change_std,change_std,block_std,block_std]

theorem block_stars (A : World) (s r n m i : A.N) :
    GoodStar A (block A s r n) i ↔ GoodStar A (block A s r m) i := by
  rw [GoodStar,GoodStar,block_const _ _ _ n m,block_X,block_X,P,P,block_ctrl,block_ctrl]

theorem Usual.gate (d : Usual A s r) (m : Live A s) (z : 0<pivot A r) (n) :
    Gate A (block A s r n) s := by
  rw [Gate_iff,block_X,blockP d.literal,blockBase d.literal,block_ctrl,d.literal,
    append_drop,m.2.2.canonical]
  exact ⟨d.reach,z,initial_self _ _ m.2.2.canonical,d.cut,d.domain,d.first,d.quiet,
    fun i h a b c => (block_stars _ _ _ _ 0 i).mpr (d.marked i h a b c)⟩

theorem block_zero (A : World) : ∀ s r, Q A (block A s r 0)=normalize A (raw A s) := by
  apply Arith.transfer (P:=fun A => ∀ s r, Q A (block A s r 0)=normalize A (raw A s))
  · route_form
  intro s r
  rw [Q_std,block_std,norm_std]
  change encode (expand (_++[_]) 0)=_
  rw [expand_zero,List.dropLast_concat]

theorem finish_block (A : World) : ∀ s r n t, Reply A s (block A s r n) t →
    raw A t=Q A (block A s r (n+1)) := by
  apply Arith.transfer (P:=fun A => ∀ s r n t, Reply A s (block A s r n) t →
    raw A t=Q A (block A s r (n+1)))
  · route_form
  intro s r n t d
  have h := (real_block d.gate).finish
  rw [block_std] at h
  simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at h
  rw [d.track.raw,done_std,size_std,Q_std,add_std,block_std,block_std]
  exact congrArg encode h


theorem Previous.table (h : Previous A s r n t) (a : Live A s) :
    raw A t=Q A (block A s r n) := by
  rcases h with ⟨rfl,rfl⟩|⟨m,rfl,g⟩
  · rw [block_zero,a.2.2.canonical]
  exact finish_block A _ _ _ _ g

theorem Previous.live (h : Previous A s r n t) (a : Live A s) : Live A t := by
  rcases h with ⟨_,rfl⟩|⟨_,_,v⟩
  · exact a
  exact v.out

theorem one_of_blocks (A : World) : ∀ s r i, ∃ n j,
    act A (append A (raw A s) r) i=take A (Q A (block A s r n)) j := by
  apply Arith.transfer (P:=fun A => ∀ s r i, ∃ n j,
    act A (append A (raw A s) r) i=take A (Q A (block A s r n)) j)
  · route_form
  intro s r i
  let X := History.diagram (raw genuine s)++[readLine r]
  rw [act_std,append_std,History.diagram_encode]
  by_cases h : i=0 ∨ (active X).pivot=0
  · refine ⟨0,(History.diagram (raw genuine s)).length,?_⟩
    rw [op,if_pos h,take_std,Q_std,block_std,History.diagram_encode,Block.Q,expand_zero,List.dropLast_concat,List.take_length]
  by_cases y : i=1
  · subst i
    refine ⟨1,X.length,?_⟩
    rw [op,if_neg h,if_pos rfl,take_std,Q_std,block_std,History.diagram_encode]
  refine ⟨i-1,(expand X (i-1)).length,?_⟩
  rw [op,if_neg h,if_neg y,take_std,Q_std,block_std,History.diagram_encode]
  exact congrArg encode List.take_length.symm


#print axioms Usual.gate
#print axioms Previous.table
#print axioms one_of_blocks

end
end GapStudy.ThreeSort.Local.Arith.Moves
