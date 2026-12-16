import PanelStair.Survey

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable IBLP IBLP.WF030
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
variable {a : A.N}

namespace Ordinary
theorem refs {s : Board} {a u m x i : ℕ} {R : ℕ → Line} (d : IBLP.WF030.Stair s a u m R)
    (l : i≤m) (w : s.on s.tip) (p : x∈(R i).pts) (lt : x<s.nxt) : s.on x := by
  have h := d.form l
  rw [h.splitPoints h.large] at p
  rcases List.mem_append.mp p with p|p
  · rcases List.mem_append.mp p with p|p
    · rcases Nat.eq_or_lt_of_le (h.leftLe p) with eq|q
      · rw [eq];exact d.piv l
      obtain ⟨_,_,c⟩ := h.leftExists p q
      rcases (d.cell l).mp c with ⟨rfl,_⟩|⟨j,b,rfl,_⟩
      · exact d.edge.left
      exact d.piv (by omega)
    rw [(h.partsOf h.large p).1];exact d.cen l
  rw [h.rightEq] at p
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp p
  have e := List.mem_range.mp mj
  by_cases z : j=(R i).count-1
  · rw [z,h.dstEnd] at lt;omega
  have c := IBLP.WF030.Cell.atIndex (r:=R i) (i:=j) (by omega)
  rcases (d.cell l).mp c with ⟨_,_,a⟩|⟨_,_,_,_,a⟩
  · rw [a];exact w
  omega
end Ordinary

theorem stair_origin (A : World) : ∀ s a u m x, Stem A s → Stair A s a u m x →
    u<tip A s ∧ father A (laterRow A s x 0)=tip A s ∧
      (∀ i j b, Cell A (laterRow A s x 0) i j b → i=a ∧ j=u ∧ b=tip A s) := by
  apply Arith.transfer (P:=fun A => ∀ s a u m x, Stem A s → Stair A s a u m x →
    u<tip A s ∧ father A (laterRow A s x 0)=tip A s ∧
      (∀ i j b, Cell A (laterRow A s x 0) i j b → i=a ∧ j=u ∧ b=tip A s))
  · route_form
  intro s a u m x w d
  have h := Ordinary.stair w d
  rw [lt_std,father_std,Ordinary.later_std,read_code]
  refine ⟨h.lt,h.start.parent,?_⟩
  intro i j b c
  rw [cell_std,read_code] at c
  exact h.start.only c

theorem stair_geometry (A : World) : ∀ s a u m x i, Stem A s → Stair A s a u m x → i≤m →
    a<pivot A (laterRow A s x i) ∧ pivot A (laterRow A s x i)<tip A s ∧
    a<center A (laterRow A s x i) ∧ (i<m → center A (laterRow A s x i)<tip A s) ∧
    minPt A (laterRow A s x i)=a ∧ head A (laterRow A s x i)=tip A s ∧
    (∀ j, mentions A (laterRow A s x i) j → j<nxt A s → on A s j) := by
  apply Arith.transfer (P:=fun A => ∀ s a u m x i, Stem A s → Stair A s a u m x → i≤m →
    a<pivot A (laterRow A s x i) ∧ pivot A (laterRow A s x i)<tip A s ∧
    a<center A (laterRow A s x i) ∧ (i<m → center A (laterRow A s x i)<tip A s) ∧
    minPt A (laterRow A s x i)=a ∧ head A (laterRow A s x i)=tip A s ∧
    (∀ j, mentions A (laterRow A s x i) j → j<nxt A s → on A s j))
  · route_form
  intro s a u m x i w d l
  have h := Ordinary.stair w d
  rw [le_std] at l
  rw [lt_std,lt_std,lt_std,lt_std,lt_std,pivot_std,center_std,minPt_std,head_std,
    Ordinary.later_std,read_code]
  have o := (h.form l).lt
  rw [h.min l] at o
  refine ⟨o,h.pivotBefore l,h.after l,h.earlier,h.min l,h.head l,?_⟩
  intro j m b
  rw [mentions_std,read_code] at m
  rw [lt_std,nxt_std] at b
  exact Ordinary.refs h l w.top m b


namespace Stair
variable (h : Stair A s a u m x) (w0 : Stem A s)
include h w0
theorem parent : father A (laterRow A s x 0)=tip A s := (stair_origin _ _ _ _ _ _ w0 h).2.1
theorem only (g : Cell A (laterRow A s x 0) i j b) : i=a ∧ j=u ∧ b=tip A s :=
  (stair_origin _ _ _ _ _ _ w0 h).2.2 _ _ _ g
theorem less : u<tip A s := (stair_origin _ _ _ _ _ _ w0 h).1
theorem left (l : i≤m) : a<pivot A (laterRow A s x i) := (stair_geometry _ _ _ _ _ _ _ w0 h l).1
theorem before (l : i≤m) : pivot A (laterRow A s x i)<tip A s :=
  (stair_geometry _ _ _ _ _ _ _ w0 h l).2.1
theorem after (l : i≤m) : a<center A (laterRow A s x i) :=
  (stair_geometry _ _ _ _ _ _ _ w0 h l).2.2.1
theorem earlier (l : i<m) : center A (laterRow A s x i)<tip A s :=
  (stair_geometry _ _ _ _ _ _ _ w0 h l.le).2.2.2.1 l

theorem refs : Refs A s x := by
  intro i l b y v t
  rw [h.length] at b
  obtain ⟨j,rfl⟩ := add_extra A _ _ l
  have q := reflect_order _ _ _ _ b
  exact (stair_geometry _ _ _ _ _ _ _ w0 h q).2.2.2.2.2.2 _ v t
#print axioms refs
end Stair

end
end GapStudy.ThreeSort.Local.Arith.Moves
