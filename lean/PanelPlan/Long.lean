import PanelPlan.Steps

namespace GapStudy.Chart
open IBLP IBLP.Shift Encodable ThreeSort.Local Arith Arith.Moves
noncomputable section
variable {X Y Z : Diagram} {k : IBLP.WF030.Block} {a b c h m n i j u v x y z L s t r : ℕ} {F J : ℕ → ℕ}
local notation "A" => genuine


/-! The first long row is also used for the width-one case,
where a full base staircase is absent. -/

theorem Built.long (r0 : Built j X F 1)
    (z : proper (X++[WF030.three (F 0) (F 1) (F 2)]))
    (y : X.length+1=F 2) : Built j (X++[WF030.three (F 0) (F 1) (F 2)]) F 2 := by
  obtain ⟨h,s,p,rfl,b⟩ := r0.found
  have a := p.anchor
  have n : nxt A s=F 2 := (address s).trans y
  have w : append A (raw A s) (threeRow A s (F 0))=
      encode (table s++[WF030.three (F 0) (F 1) (F 2)]) := by
    erw [append_std,threeRow,three_std,read_code,b.top,n]
  have g : Triple A s (F 0) := by
    refine ⟨a.live,by rw [b.top];exact b.price _ le_rfl,a.cold,?_,?_⟩
    · erw [b.top];exact b.edge _ (by decide)
    erw [w,reach_lit];exact z
  have e := p.long (Nat.zero_lt_succ _) g (le_std _ _ |>.mpr le_rfl)
  have t := added a.live (threeRow A s (F 0)) (@HAdd.hAdd _ _ _ (@instHAdd _ (numAdd genuine)) 1 1) 0 0 0
  refine ⟨_,_,e,?_,b.push a.live g.silent.tack y ?_⟩
  · change History.diagram (raw A (tripled A s (F 0)))=_
    erw [tripled,t.rows,w,History.diagram_encode]
  exact t.slot.trans (add_std 1 1)

theorem built_base (j : ℕ) : Built j IBLP.base spineAt 1 := by
  have q := initial_seat A
  have e := q.stair
  have a := e.silent q.live q.cold
  have b : Build A (j+1) 0 (spineAt 0) (highStart A) := by
    have m : tip A (platform A)=spineAt 0 :=
      (platform_shape A).2.1.trans (add_std 1 1)
    exact m ▸ (Build.first  («A»:=genuine) (r:=j+1))
  have f : table (highStart A)=IBLP.base := by
    unfold table highStart
    erw [e.written.rows,firstThree,diagram_std,History.diagram_encode]
  have k : Rail (platform A) spineAt 0 := by
    have l := q.live.1.stem
    have z : tip A (platform A)=spineAt 0 :=
      (platform_shape A).2.1.trans (add_std 1 1)
    refine ⟨?_,fun i h => (Nat.not_lt_zero _ h).elim,?_,z⟩
    · intro i h;obtain rfl := Nat.eq_zero_of_le_zero h;exact z ▸ l.top
    intro i h;obtain rfl := Nat.eq_zero_of_le_zero h
    exact z ▸ q.last
  have id : lengthAt (platform A)=spineAt 1 := by
    erw [lengthAt,table,(platform_shape A).2.2.1,append_std,append_std,
      EmptyCode,diagram_std,History.diagram_encode,History.diagram_encode,History.diagram_encode]
    rfl
  refine ⟨_,_,b,f,k.push q.live a.tack id ?_⟩
  erw [highStart,e.written.slot,q.last]
  exact add_std 0 1

theorem built_four (j : ℕ) : Built j IBLP.four spineAt 2 := by
  apply (built_base j).long _ rfl
  have q : proper IBLP.B := ⟨0,by rw [takeB];exact Path.here _⟩
  exact q.prefix (List.prefix_append _ _)

#print axioms built_four

end
end GapStudy.Chart
