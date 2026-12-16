import PanelTack.Easy

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The first two literal rows below 030. -/
open IBLP Encodable
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem EmptyCode_def {Γ : Context} : Term Γ (fun A _ => EmptyCode A) :=
  Term.numeral _
theorem empty_len (A : World) : size A (EmptyCode A)=0 := by
  apply Arith.transfer (P:=fun A => size A (EmptyCode A)=0)
  · route_form
  rw [EmptyCode,diagram_std,size_std,History.diagram_encode];rfl

theorem base_paths (A : World) : Reach A (EmptyCode A) ∧
    Reach A (append A (EmptyCode A) (two A 0 1)) ∧
    Reach A (append A (append A (EmptyCode A) (two A 0 1)) (three A 0 1 (1+1))) := by
  apply Arith.transfer (P:=fun A => Reach A (EmptyCode A) ∧
    Reach A (append A (EmptyCode A) (two A 0 1)) ∧
    Reach A (append A (append A (EmptyCode A) (two A 0 1)) (three A 0 1 (1+1))))
  · route_form
  rw [EmptyCode,diagram_std,two_std,add_std,three_std,append_std,append_std,
    History.diagram_encode,History.diagram_encode,read_code,read_code,reach_lit,reach_lit,reach_lit]
  have p : proper IBLP.B := ⟨0,by rw [takeB];exact Path.here _⟩
  refine ⟨p.prefix List.nil_prefix,p.prefix ?_,p.prefix ?_⟩
  · exact ⟨IBLP.B.tail,rfl⟩
  exact ⟨IBLP.B.tail.tail,rfl⟩


def blank (A : World) (o : A.N) := normalizeBoard A (extend A 0 (EmptyCode A) 0 0 o 0 0)
theorem blank_def {Γ : Context} {o : Value Γ} (h0 : Term Γ o) :
    Term Γ (fun A ctx => blank A (o A ctx)) := by
  unfold blank
  route_form


theorem blank_read (A : World) (o : A.N) : Normalize A (blank A o) ∧
    raw A (blank A o)=EmptyCode A ∧ tip A (blank A o)=0 ∧
    (∀ i, on A (blank A o) i ↔ i=0) ∧ Endpoint A (blank A o) 0 0 o 0 0 := by
  let B := extend A 0 (EmptyCode A) 0 0 o 0 0
  have u : raw A B=EmptyCode A := A.raw.left_pair ..
  have e : tip A B=0 := by rw [tip];unfold B extend;rw [A.raw.right_pair,A.raw.left_pair]
  have p : Endpoint A B 0 0 o 0 0 := endpoint_read
  have z : ∀ i, on A B i ↔ i=0 := by
    intro i
    refine ⟨?_,fun h => h.symm ▸ p.marked⟩
    intro q
    apply le_antisymm _ (zero_bound _ _)
    exact le_of_not_gt (fun l => fork_more l 0 (entry A 0 o 0 0)
      ((same_entry (s:=B) (show item A B i=_ from entry_same)).on.mp q))
  have a := same_normal A B (fun i h => ((z i).mp h).trans_le (zero_bound _ _))
  exact ⟨a.clean_eq.symm,a.raw.symm.trans u,a.tip.symm.trans e,fun i => (a.item _).on.symm.trans
    (z i),p.keep (a.item _)⟩

theorem blank_live (A : World) (o : A.N) : Live A (blank A o) := by
  obtain ⟨_,x,y,z,p⟩ := blank_read A o
  have bad {i j} (e : edge A (blank A o) i j) : False :=
    e.lt.ne (((z i).mp e.left).trans ((z j).mp e.right).symm)
  refine ⟨⟨⟨fun _ a => ((z _).mp a).trans_le (zero_bound _ _),p.marked,
    by rw [y];exact p.marked,fun _ a => (((z _).mp a).trans y.symm).le,
    fun _ a b => (b.ne' ((z _).mp a)).elim,fun _ _ _ e => (bad e).elim,p.slot,
    fun _ _ e => (bad e).elim,?_⟩,?_,fun _ _ e => (bad e).elim⟩,?_,by rw [x];exact (base_paths A).1⟩
  · intro i a _
    rw [(z _).mp a,p.slot]
  · intro i a b
    rw [(z _).mp a] at b
    exact (p.hot.mp b rfl).elim
  intro i v t h _ _ _ _ b
  rw [(z _).mp h] at b
  exact ((zero_bound _ _).not_gt b).elim

theorem no_cut (A : World) (o k : A.N) : ¬ Gate A k (blank A o) :=
  fun h => h.pos.ne' (((blank_read A o).2.2.2.1 _).mp h.cut)

theorem empty_pair (A : World) (o : A.N) : PairRow A (blank A o) := by
  obtain ⟨_,x,y,_,p⟩ := blank_read A o
  refine ⟨blank_live A o,by rw [y];exact p.slot,by rw [y];exact fun h => p.hot.mp h rfl,?_⟩
  rw [twoRow,nxt,y,x,empty_len,zero_add]
  exact (base_paths A).2.1

theorem first_three (A : World) (o : A.N) : Triple A (paired A (blank A o)) 0 := by
  obtain ⟨_,x,y,_,_⟩ := blank_read A o
  have a := empty_pair A o
  have b := added a.live (twoRow A (blank A o)) 1 0 0 0
  have d := a.silent
  have h : tip A (paired A (blank A o))=nxt A (blank A o) := b.endAt
  have m : raw A (paired A (blank A o))=append A (EmptyCode A) (two A 0 1) := by
    rw [paired,b.rows,twoRow,nxt,y,x,empty_len,zero_add]
  refine ⟨d.ready,by rw [h];exact b.slot,by rw [h];exact d.idle,?_,?_⟩
  · have e := d.tack.last
    rw [y] at e
    rw [h];exact e
  rw [threeRow,h,nxt,nxt,m,x,append_size,empty_len,zero_add]
  exact (base_paths A).2.2

#print axioms first_three

end
end GapStudy.ThreeSort.Local.Arith.Moves
