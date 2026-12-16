import PanelGrow.Flight

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! A full nonempty family is exactly a flight, including all
intermediates inside the actual computed code of the new diagram. -/
open IBLP IBLP.WF030 Encodable
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
theorem next_front (A : World) : ∀ k i, Verified A k → P A k ≤ i → i<size A (X A k) →
    initial A (front A k i) (done A k i) ∧
    size A (done A k i)=size A (front A k i)+(len A (pad A k i)+1) := by
  apply Arith.transfer (P:=fun A => ∀ k i, Verified A k → P A k ≤ i → i<size A (X A k) →
    initial A (front A k i) (done A k i) ∧
    size A (done A k i)=size A (front A k i)+(len A (pad A k i)+1))
  · route_form
  intro k i d l b
  rw [le_std,P_std] at l
  rw [lt_std,size_std] at b
  have z := (verified_std d).1
  rw [initial,take_std,size_std,size_std,front_std (Nat.lt_of_lt_of_le z.pos l),done_std,
    History.diagram_encode,History.diagram_encode,add_std,add_std,len_std,pad_std,read_nums]
  rw [z.split l,List.take_left,List.length_append,z.packetLength l]
  exact ⟨rfl,rfl⟩


abbrev familyTable (A : World) (k s : A.N) := done A k (nxt A s)
abbrev member (A : World) (k s i : A.N) := rowAt A k (nxt A s) i
abbrev boards (A : World) (k s t i : A.N) := chain A t (familyTable A k s) i
abbrev result (A : World) (k s t : A.N) := boards A k s t (countNew A k s+1)
theorem familyTable_def {Γ : Context} {k s : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) :
    Term Γ (fun A ctx => familyTable A (k A ctx) (s A ctx)) := by
  unfold familyTable
  route_form

theorem member_def {Γ : Context} {k s i : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ i) :
    Term Γ (fun A ctx => member A (k A ctx) (s A ctx) (i A ctx)) := by
  unfold member
  route_form

theorem boards_def {Γ : Context} {k s t i : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ i) :
    Term Γ (fun A ctx => boards A (k A ctx) (s A ctx) (t A ctx) (i A ctx)) := by
  unfold boards
  route_form

theorem result_def {Γ : Context} {k s t : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) :
    Term Γ (fun A ctx => result A (k A ctx) (s A ctx) (t A ctx)) := by
  unfold result
  route_form


structure Growth (A : World) (s r k t : A.N) : Prop where
  old : Liftable A s r
  red : slot A s (center A r)=0
  scan : Scan A s r k t

theorem Growth_iff {A : World} {s r k t : A.N} : Growth A s r k t ↔
    (Liftable A s r) ∧
    (slot A s (center A r)=0) ∧
    (Scan A s r k t) := by
  constructor
  · intro t;exact ⟨t.old,t.red,t.scan⟩
  rintro ⟨v0,v1,v2⟩
  exact ⟨v0,v1,v2⟩

theorem Growth_def {Γ : Context} {s r k t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ r) (h2 : Term Γ k) (h3 : Term Γ t) :
    Def Γ (fun A ctx => Growth A (s A ctx) (r A ctx) (k A ctx) (t A ctx)) := by
  simp only [Growth_iff]
  route_form


namespace Scan
variable (d : Scan A s r k t)
include d

theorem scene : Scene A t (familyTable A k s) (countNew A k s+1) ∧
    Arith.size A (raw A t)+(countNew A k s+1)=Arith.size A (familyTable A k s) := by
  have h := next_front A k (nxt A s) d.got.verified d.got.cap d.room
  have z : Arith.size A (raw A t)+(countNew A k s+1)=Arith.size A (familyTable A k s) := by
    rw [d.got.rows];exact h.2.symm
  exact ⟨⟨by rw [d.got.rows];exact h.1,z.le,d.got.verified.done d.got.cap d.room⟩,z⟩

theorem actual (i) : laterRow A t (familyTable A k s) i=member A k s i := by
  rw [laterRow,d.got.endLine]

theorem board_next (i) :
    boards A k s t (i+1)=shortStep A (boards A k s t i) (member A k s i) := by
  unfold boards
  rw [chain_step d.got.out.2.2.canonical,d.actual]

theorem final_center :
    center A (member A k s (countNew A k s))=φ A k (center A r) := by
  rw [member,(d.steps le_rfl).2,d.size,Reply.partEnd]

theorem earlier (l : i<countNew A k s) :
    center A (member A k s i)<φ A k (center A r) := by
  rw [member,(d.steps l.le).2]
  exact (d.got.arc d.work.central.right ((zero_bound _ _).trans_lt d.work.central.lt)).atLt
    d.got.out.1.stem ((succ_le.mpr l).trans_eq d.size)
end Scan

namespace Growth
variable (g : Growth A s r k t)
local notation "N" => countNew A k s
local notation "Y" => familyTable A k s
include g

theorem cont (l : i≤N) : ¬start A t (center A (member A k s i)) := by
  have d := g.scan
  have e := d.work.central
  have z := d.got.quiet e.left e.right e.lt.le
    (shut.single d.got.src.1.stem e g.old.cont)
  rw [member,(d.steps l).2]
  have v := d.got.arc e.right ((zero_bound _ _).trans_lt e.lt)
  have le := add_le_add_left (l.trans_eq d.size) 1
  have h := v.strict d.got.out.1.stem ((zero_bound A i).trans_lt (lt_succ.mpr le_rfl)) le
  rw [at_zero] at h
  change φ A k (q A s (center A r)) < part A k s t (center A r) (i+1) at h
  rw [e.qeq] at h
  exact z _ (v.marked le) h (v.le d.got.out.1.stem le)

theorem build : Flight A t Y N := by
  have d := g.scan
  have f := d.fixed (zero_bound _ _)
  refine ⟨d.scene.1,d.got.out,?_,?_,?_,?_,?_⟩
  · rw [d.actual];exact d.top
  · rw [d.actual,member,f.2,(d.got.icon d.work.imageHead).start];exact g.old.openAt
  · intro i l
    rw [d.actual,d.actual];exact neighbor _ _ _ _ _ _ d l
  · intro i l
    rw [d.actual];exact d.center_edge l
  intro i l
  rw [d.actual];exact g.cont l.le

theorem live : Live A (result A k s t) :=
  g.build.done (by rw [g.scan.actual];exact g.cont le_rfl)

theorem lift (l : i≤N) : Liftable A (boards A k s t i) (member A k s i) := by
  have v := g.build.lift l (by rw [g.scan.actual];exact g.cont l)
  rw [g.scan.actual] at v;exact v

theorem table : raw A (result A k s t)=Y :=
  scene_closed g.scan.scene.1 g.scan.scene.2

#print axioms build
#print axioms lift
end Growth

end
end GapStudy.ThreeSort.Local.Arith.Moves
