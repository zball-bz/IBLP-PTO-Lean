import PanelStair.Return

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a : A.N}

structure Survey (A : World) (k s t a u m x : A.N) : Prop where
  stair : Stair A s a u m x
  got : Receipt A s k t
  one : slot A s u=1
  cold : ¬hot A s (tip A s)
  sub : initial A x (drop A (X A k))
  blue : Blue A s k t

theorem Survey_iff {A : World} {k s t a u m x : A.N} : Survey A k s t a u m x ↔
    (Stair A s a u m x) ∧
    (Receipt A s k t) ∧
    (slot A s u=1) ∧
    (¬hot A s (tip A s)) ∧
    (initial A x (drop A (X A k))) ∧
    (Blue A s k t) := by
  constructor
  · intro t;exact ⟨t.stair,t.got,t.one,t.cold,t.sub,t.blue⟩
  rintro ⟨v0,v1,v2,v3,v4,v5⟩
  exact ⟨v0,v1,v2,v3,v4,v5⟩

theorem Survey_def {Γ : Context} {k s t a u m x : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ a) (h4 : Term Γ u) (h5 : Term Γ m) (h6 : Term Γ x) :
    Def Γ (fun A ctx => Survey A (k A ctx) (s A ctx) (t A ctx) (a A ctx) (u A ctx) (m A ctx) (x A ctx)) := by
  simp only [Survey_iff]
  route_form


abbrev lastAt (A : World) (s m : A.N) := nxt A s+m
abbrev seatSize (A : World) (k s t m : A.N) :=
  φ A k (lastAt A s m)-nxt A t+len A (pad A k (lastAt A s m))
abbrev seatTable (A : World) (k s m : A.N) := done A k (lastAt A s m)

theorem lastAt_def {Γ : Context} {s m : Value Γ} (h0 : Term Γ s) (h1 : Term Γ m) :
    Term Γ (fun A ctx => lastAt A (s A ctx) (m A ctx)) := by
  unfold lastAt
  route_form

theorem seatSize_def {Γ : Context} {k s t m : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ m) :
    Term Γ (fun A ctx => seatSize A (k A ctx) (s A ctx) (t A ctx) (m A ctx)) := by
  unfold seatSize
  route_form

theorem seatTable_def {Γ : Context} {k s m : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ m) :
    Term Γ (fun A ctx => seatTable A (k A ctx) (s A ctx) (m A ctx)) := by
  unfold seatTable
  route_form


theorem Survey.startEdge (d : Survey A k s t a u m x) : edge A t (φ A k a) (φ A k u) :=
  let g := d.stair.firstEdge
  d.got.single g (d.blue u g.right ((zero_bound _ _).trans_lt g.lt) (by rw [d.one];exact (pos_one _).ne'))

theorem Survey.limit (d : Survey A k s t a u m x) : lastAt A s m<size A (X A k) :=
  d.stair.length.symm.trans_lt (before_control _ _ _ d.got.verified d.sub)

theorem Survey.reached (d : Survey A k s t a u m x) : Reach A (seatTable A k s m) :=
  d.got.verified.done (d.got.cap.trans le_self_add) d.limit

namespace Ordinary
open Encodable IBLP IBLP.WF030 IBLP.Shift
variable {s t a u m x i y k : ℕ}

theorem visible (d : Receipt genuine s k t) :
    VisiblePart (blockAt k) (frame d.src.1.stem) (frame d.out.1.stem) := by
  have b := (verified_std d.verified).1
  have c := d.cap
  have h := d.endLine
  have p := before_control _ _ _ d.verified d.sub
  rw [le_std,P_std,nxt_std] at c
  rw [nxt_std,nxt_std,φ_std] at h
  rw [lt_std,size_std,size_std] at p
  refine ⟨b.toSetUp,c,output d,h,b.hits p,rows_std d.out,?_⟩
  intro i j e
  have v := d.path ((edge_frame d.src.1.stem ..).mpr e)
  rw [φ_std,φ_std,mid_std] at v
  have u := (arc_frame d.out.1.stem ..).mp v
  have q : q genuine s j=(frame d.src.1.stem).q j := q_std _ _
  rw [middle,q] at u
  exact u

theorem survey (d : Survey genuine k s t a u m x) :
    NumericSurvey (blockAt k) (frame d.got.src.1.stem) (frame d.got.out.1.stem)
      a u m (readDeck s x) := by
  have h := d.startEdge
  have v := d.got.cold d.cold
  have l := initial_std d.sub
  rw [φ_std,φ_std,edge_frame d.got.out.1.stem] at h
  rw [φ_std] at v
  rw [drop_std,History.diagram_encode,read_eq d.stair] at l
  exact ⟨stair d.got.src.1.stem d.stair,visible d.got,h,v,l⟩

theorem size_survey (d : Survey genuine k s t a u m x) : seatSize genuine k s t m =
    (blockAt k).spanLen (frame d.got.src.1.stem) (frame d.got.out.1.stem) m := by
  rw [seatSize,add_std,sub_std,φ_std,len_std,pad_std,read_nums,lastAt,add_std,nxt_std,nxt_std];rfl

theorem table_survey (d : Survey genuine k s t a u m x) :
    History.diagram (seatTable genuine k s m)=History.diagram (raw genuine t)++
      deck ((blockAt k).chunk (frame d.got.out.1.stem))
        ((blockAt k).spanLen (frame d.got.src.1.stem) (frame d.got.out.1.stem) m) := by
  have b := (survey d).assembles
  rw [←deck_eq,←deck_eq,List.length_append,deck_length] at b
  rw [seatTable,lastAt,done_std,add_std,nxt_std,History.diagram_encode]
  rw [Nat.add_right_comm _ 1 m]
  exact b
end Ordinary

theorem moved_stair (A : World) : ∀ k s t a u m x, Survey A k s t a u m x →
    Stair A t (φ A k a) (φ A k u) (seatSize A k s t m) (seatTable A k s m) := by
  apply Arith.transfer (P:=fun A => ∀ k s t a u m x, Survey A k s t a u m x →
    Stair A t (φ A k a) (φ A k u) (seatSize A k s t m) (seatTable A k s m))
  · route_form
  intro k s t a u m x d
  rw [φ_std,φ_std,Ordinary.size_survey d]
  exact Ordinary.project d.got.out.2.2.canonical (Ordinary.survey d).stair
    (Ordinary.table_survey d) d.reached


#print axioms moved_stair

end
end GapStudy.ThreeSort.Local.Arith.Moves
