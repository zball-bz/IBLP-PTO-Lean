import PanelRoot.First

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

theorem first_gap (A : World) :
    raw A (initialOne A)=append A (EmptyCode A) (two A 0 1) ∧
    tip A (initialOne A)=1 ∧ nxt A (initialOne A)=1+1 := by
  obtain ⟨_,x,y,_,_⟩ := blank_read A 1
  have p := added (blank_live A 1) (twoRow A (blank A 1)) 1 0 0 0
  have r : raw A (initialOne A)=append A (EmptyCode A) (two A 0 1) := by
    rw [initialOne,paired,p.rows,twoRow,nxt,x,y,empty_len,zero_add]
  exact ⟨r,by rw [initialOne,paired,p.endAt,nxt,x,empty_len,zero_add],
    by rw [nxt,r,append_size,empty_len,zero_add]⟩

theorem first_blue (A : World) : Live A (initialTwo A) ∧
    slot A (initialTwo A) (tip A (initialTwo A))≠0 ∧
    tip A (initialTwo A)=1+1 ∧
    raw A (initialTwo A)=append A (append A (EmptyCode A) (two A 0 1)) (three A 0 1 (1+1)) := by
  have k := first_three A 1
  have y := added k.live (threeRow A (initialOne A) 0) (1+1) 0 0 0
  obtain ⟨p,q,r⟩ := first_gap A
  refine ⟨k.silent.ready,?_,y.endAt.trans r,?_⟩
  · rw [initialTwo,tripled,y.endAt,y.slot]
    exact ((pos_one A).trans_le le_self_add).ne'
  rw [initialTwo,tripled,y.rows,threeRow,q,r,p]

theorem platform_shape (A : World) : Live A (platform A) ∧
    tip A (platform A)=1+1 ∧
    raw A (platform A)=append A (append A (EmptyCode A) (two A 0 1)) (three A 0 1 (1+1)) ∧
    edge A (platform A) 0 1 ∧ edge A (platform A) 1 (tip A (platform A)) := by
  have l := first_three A 1
  obtain ⟨p,q,r,s⟩ := first_blue A
  have u := promoted_prune p.1.stem (o:=0) (.inl q)
  have v := promoted_data p.1.stem 0
  have a := (first_gap A).2.1
  have i : edge A (initialTwo A) 0 (tip A (initialOne A)) :=
    l.silent.tack.keep l.live.1.stem l.edge
  have b : edge A (initialTwo A) (tip A (initialOne A)) (tip A (initialTwo A)) := by
    rw [initialTwo,l.silent.tack.endAt]
    exact l.silent.tack.last
  rw [a] at i b
  refine ⟨u.live p,v.tip.trans r,v.rows.trans s,u.common.edges i (b.lt.le.trans_eq v.tip.symm),?_⟩
  exact u.common.edges (v.tip.symm ▸ b) le_rfl

#print axioms platform_shape

end
end GapStudy.ThreeSort.Local.Arith.Moves
