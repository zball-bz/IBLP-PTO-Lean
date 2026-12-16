import YNext.Initial

/-! Coordinates for a single *untrimmed* raw copy. The old final
position is now the image of the old pivot. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Cut
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
variable (a : Cut X)
include a

theorem length : (W).length=N+(N-P) := a.ready.size
theorem topAt : σ P=N := a.ctrl.apTop a.room.le
theorem maps (e : i ≤ K) : σ ((C).atN i)=(C).dst i :=
  Layout.applyIndex a.ctrl (by rw [a.top.count];omega)
theorem past (b : x<L) : σ x=x := a.steady b 1
theorem domain (b : x ∈ (C).pts) : CanSend C x := a.ctrl.domain b

theorem old (h : CanSend C x) (l : x<P) : σ x < N :=
  (a.ctrl.mapped a.room.le (h.mid l.le) l).1

theorem cases_low (h : CanSend C x) (l : x<P) :
    x<L ∨ ∃ i, i<K ∧ (C).atN i=x := by
  by_cases q : x<L
  · exact .inl q
  have e := List.mem_of_mem_take (h (Nat.le_of_not_gt q) l)
  exact .inr ⟨_,a.ctrl.oldLoc e l,Line.indexValue e⟩

theorem send_dom (h : Under X x y) (py : P≤y) (b : y ≤ N) : CanSend C x := by
  intro l t
  have m : Under X x P := h.left (a.allUnder py b) t.le
  obtain ⟨i,g,e⟩ := a.top.frontTrack.index m l
  exact a.domain (e ▸ a.top.left (g.trans (by rw [a.top.count];omega))) l t

theorem send_eq (da : CanSend C x) (db : CanSend C y) (e : σ x=σ y) : x=y := by
  rcases lt_trichotomy x y with u|u|u
  · exact ((a.order da db u).ne e).elim
  · exact u
  exact ((a.order db da u).ne e.symm).elim

theorem grow : N<(IBLP.copy X).length := by rw [a.length];have := a.room;omega

theorem in_block (l : P≤ i) (b : i≤N) : N≤σ i ∧ σ i≤(IBLP.copy X).length := by
  rw [a.strip l,a.length];have:=a.room;omega

theorem in_tail (l : P≤ i) (b : i<N) : σ i<(IBLP.copy X).length := by
  rw [a.strip l,a.length];omega

theorem old_or_new (h : Site W i) :
    (Site X i ∧ i<N) ∨ ∃ j, P ≤ j ∧ j ≤ N ∧ i=σ j := by
  by_cases v : i<N
  · exact .inl ⟨⟨h.1,v.le⟩,v⟩
  have w := h.2
  rw [a.length] at w
  have := a.room
  let j := P+(i-N)
  have e : P≤j := Nat.le_add_right _ _
  exact .inr ⟨j,e,by unfold j;omega,by rw [a.strip e];unfold j;omega⟩

theorem shifted (l : P ≤ i) (b : i≤N) : Site W (σ i) := by
  have h := a.in_block l b
  exact ⟨(Nat.zero_lt_of_lt a.room).trans_le h.1,h.2⟩

theorem face (l : P ≤ i) (b : i≤N) :
    Mapped σ (line X i) (line W (σ i)) := a.single l b

theorem pushed (l : P ≤ i) (b : i≤N) :
    (line W (σ i)).father = σ (line X i).father :=
  (a.face l b).father (a.row (a.live l b)).sh

theorem kept_path (h : Under X x y) (l : y<N) : Under W x y :=
  h.change (fun _ p b => a.kept p (b.trans_lt l)) (l.trans a.grow).le

theorem early_path (h : Under W x y) (l : y<N) : Under X x y :=
  h.change (fun _ p b => (a.kept p (b.trans_lt l)).symm) l.le

theorem top_parent (p : 0<K) : (line W N).father=(C).father := by
  have b := a.pushed le_rfl a.room.le
  rw [a.topAt,←a.top.fwd p,a.maps (Nat.sub_le _ _),a.top.backFather p] at b
  exact b

theorem moved_parent (p : K=0) : (line W N).father=(line X P).father := by
  have b := a.pushed le_rfl a.room.le
  have d := (a.row (a.live le_rfl a.room.le)).sh.left
  rw [a.topAt,a.past (by rw [(a.top.flat p).1];exact d)] at b
  exact b

theorem boundary (n : x<N) (p : 0<K) :
    Under W x N ↔ Under X x N := by
  have l : Qedge X (C).father N := ⟨a.ctrl.left,le_rfl,congrArg Line.father (activeLine X)⟩
  have r : Qedge W (C).father N := ⟨a.ctrl.left,a.grow.le,a.top_parent p⟩
  exact ⟨fun h => (a.early_path (h.pop r n) a.ctrl.left).step l,
    fun h => (a.kept_path (h.pop l n) a.ctrl.left).step r⟩

theorem boundary_zero (n : x<N) (p : K=0) :
    Under W x N ↔ x<P ∧ Under X x P := by
  have b := (a.row (a.live le_rfl a.room.le)).sh.left
  have l : Qedge X (line X P).father P := ⟨b,a.room.le,rfl⟩
  have r : Qedge W (line X P).father N := ⟨b.trans a.room,a.grow.le,a.moved_parent p⟩
  exact ⟨fun h => ⟨(h.pop r n).le.trans_lt b,(a.early_path (h.pop r n) r.lt).step l⟩,
    fun h => (a.kept_path (h.2.pop l h.1) r.lt).step r⟩

theorem shift_edge (g : Qedge X x y) (p : P ≤ y) : Qedge W (σ x) (σ y) := by
  have l : CanSend C x := a.send_dom (.one g) p g.bound
  exact ⟨a.order l (fun _ b => (b.not_ge p).elim) g.lt,
    (a.in_block p g.bound).2,(a.pushed p g.bound).trans (congrArg σ g.father)⟩

theorem lift_edge (g : Qedge X x y) (l : CanSend C y) (h : y≠L) :
    Qedge W (σ x) (σ y) := by
  by_cases b : P ≤ y
  · exact a.shift_edge g b
  rcases a.cases_low l (by omega) with q|⟨i,t,e⟩
  · rw [a.past q,a.past (g.lt.trans q)]
    have o := g.lt
    exact ⟨o,g.bound.trans a.grow.le,by rw [a.kept (by omega) (by have:=a.room;omega),g.father]⟩
  cases i with
  | zero => exact (h e.symm).elim
  | succ i =>
    have w := a.top.frontTrack.edge i (by omega)
    rw [e] at w
    rw [← (g.father.symm.trans w.father).symm,←e,a.maps (by omega),a.maps (by omega)]
    have r := a.top.back.edge i (by omega)
    exact ⟨r.lt,r.bound.trans a.grow.le,by rw [a.kept (Nat.zero_lt_of_lt r.lt) (a.top.tail t),r.father]⟩

#print axioms shift_edge
#print axioms boundary
end Cut
end YNext
