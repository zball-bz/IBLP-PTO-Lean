import PanelTack.Silent

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open IBLP IBLP.WF030 IBLP.Shift Encodable
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem plain_std {k : Block} {i} {r : Line} (g : AtBlock k) (l : k.P ≤ i) (p : i<k.X.length)
    (e : k.row i=r) (h : r.period=1) (v : r.marks=[]) :
    k.done i=k.front i++[⟨1,r.pts.map k.φ,[]⟩] := by
  have m := g.mapped l p
  subst r
  have b := g.blank l p v
  have t : k.pad i=[] := by rw [Block.padEq,b];simp [IBLP.gap,m.per,h]
  rw [g.split l,Block.groupNil t,b]
  have q : k.basic i=⟨1,(k.row i).pts.map k.φ,[]⟩ := by
    rw [←(show (k.basic i).period=1 from m.per.trans h),←m.pts,←g.noMarks l p v]
  rw [q]

theorem plain_two (A : World) : ∀ k i p, Verified A k → P A k ≤ i → i<size A (X A k) →
    row A (X A k) i=two A p i →
    done A k i=append A (front A k i) (two A (φ A k p) (φ A k i)) := by
  apply Arith.transfer (P:=fun A => ∀ k i p, Verified A k → P A k ≤ i → i<size A (X A k) →
    row A (X A k) i=two A p i →
    done A k i=append A (front A k i) (two A (φ A k p) (φ A k i)))
  · route_form
  intro k i p z l h e
  rw [le_std,P_std] at l
  rw [lt_std,size_std] at h
  rw [row_std,rowCode,two_std] at e
  have d := (verified_std z).1
  rw [front_std (Nat.lt_of_lt_of_le d.pos l),φ_std,φ_std,two_std,append_std,read_code,History.diagram_encode,done_std]
  exact congrArg encode (plain_std d l h (show (blockAt k).row i=IBLP.WF030.two p i from
    encode_injective e) rfl rfl)

theorem plain_three (A : World) : ∀ k i a p, Verified A k → P A k ≤ i → i<size A (X A k) →
    row A (X A k) i=three A a p i →
    done A k i=append A (front A k i) (three A (φ A k a) (φ A k p) (φ A k i)) := by
  apply Arith.transfer (P:=fun A => ∀ k i a p, Verified A k → P A k ≤ i → i<size A (X A k) →
    row A (X A k) i=three A a p i →
    done A k i=append A (front A k i) (three A (φ A k a) (φ A k p) (φ A k i)))
  · route_form
  intro k i a p z l h e
  rw [le_std,P_std] at l
  rw [lt_std,size_std] at h
  rw [row_std,rowCode,three_std] at e
  have d := (verified_std z).1
  rw [front_std (Nat.lt_of_lt_of_le d.pos l),φ_std,φ_std,φ_std,three_std,append_std,
    read_code,History.diagram_encode,done_std]
  exact congrArg encode (plain_std d l h (show (blockAt k).row i=IBLP.WF030.three a p i from
    encode_injective e) rfl rfl)


theorem occurs_std {i l : ℕ} : occurs genuine i l ↔ i∈nums l := by
  rw [List.mem_iff_getElem,occurs]
  constructor
  · rintro ⟨j,b,a⟩
    rw [lt_std,len_std] at b
    rw [nth_std,List.getElem?_eq_getElem b,Option.getD_some] at a
    exact ⟨j,b,a⟩
  rintro ⟨j,b,e⟩
  exact ⟨j,by rw [lt_std,len_std];exact b,by rw [nth_std,List.getElem?_eq_getElem b,Option.getD_some,e]⟩

theorem two_member (A : World) : ∀ i x y, occurs A i (pts A (two A x y)) ↔ i=x ∨ i=y := by
  apply Arith.transfer (P:=fun A => ∀ i x y, occurs A i (pts A (two A x y)) ↔ i=x ∨ i=y)
  · route_form
  intro i x y
  rw [occurs_std,two_std,pts,eval_lift,read_code,read_nums]
  simp

theorem three_member (A : World) : ∀ i x y z, occurs A i (pts A (three A x y z)) ↔ i=x ∨ i=y ∨ i=z := by
  apply Arith.transfer (P:=fun A => ∀ i x y z, occurs A i (pts A (three A x y z)) ↔ i=x ∨ i=y ∨ i=z)
  · route_form
  intro i x y z
  rw [occurs_std,three_std,pts,eval_lift,read_code,read_nums]
  simp

#print axioms plain_three

end
end GapStudy.ThreeSort.Local.Arith.Moves
