import PanelJoin.Paint

namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}


/-! The rank of the sole new mark retains both of its actual
coordinates. In particular we do not use a definable collapse of
the order of positions to numbers. -/
structure Extra (t : History.TrueArithmetic M) (c r d s : Obj D) : Prop where
  joined : Joined t d s
  label : pos s (nxt (digits D t) (sheet d))=c
  index : natObj D (Arith.Moves.slot (digits D t) (sheet s) (nxt (digits D t) (sheet d)))=r

def Quiet (t : History.TrueArithmetic M) (c r d s : Obj D) :=
  Extra t c r d s ∧ ¬hot (digits D t) (sheet s) (nxt (digits D t) (sheet d))

variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem cert_Extra {w : X → Obj D} (q : Datum H τ x) (e : Datum H τ y)
    (p : Datum H τ z) (b : Datum H τ w) :
    Ground H τ (fun i => Extra t (x i) (y i) (z i) (w i)) := by
  have g : Ground H τ (fun i => Joined t (z i) (w i) ∧
      pos (w i) (nxt A (sheet (z i)))=x i ∧
      natObj D (Arith.Moves.slot A (sheet (w i)) (nxt A (sheet (z i))))=y i) := by lab_form
  exact Ground.cast g fun _ _ =>
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun v => ⟨v.joined,v.label,v.index⟩⟩

theorem cert_Quiet {w : X → Obj D} (q : Datum H τ x) (e : Datum H τ y)
    (p : Datum H τ z) (b : Datum H τ w) :
    Ground H τ (fun i => Quiet t (x i) (y i) (z i) (w i)) := by
  unfold Quiet
  lab_form

theorem Extra.receive (a0 : Extra t c r d s) (p1 : Paint t v s)
    (q0 : Challenge t v G θ s k u) (p : Plays t H v θ) (ws : W.has s)
    (cert : Cert v G θ c r d) : ∃ w, Got t v d k u w ∧ Cert v G θ c r w := by
  have h := a0.joined.receive p1 q0 p ws
  erw [a0.label,a0.index] at h
  exact h cert

theorem Quiet.room (a0 : Quiet t c r d s) (H : Gauge W K P G)
    (p1 : Paint t v s) (ws : W.has s) (hj : Here j)
    (h : before c i ∨ c=i ∧ mem r j) : RoomFor t i j s := by
  apply p1.room_last H ws hj
  · unfold RankLt
    erw [a0.1.joined.numeric.endAt,a0.1.label,a0.1.index]
    exact h
  erw [a0.1.joined.numeric.endAt]
  exact fun z => (a0.2 z).elim

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Quiet.result (a0 : Quiet t c r d s) (a1 : Quiet t c r w g)
    (b : Got t v d k u w) (p1 : Paint t v g)
    (st : Step A (sheet s) k (sheet u) (sheet g)) : Result t v s k u g := by
  refine b.finish a0.1.joined a1.1.joined.along st p1 ?_ (fun z => (a0.2 z).elim)
  erw [←b.numeric.endLine,a1.1.label,a0.1.label]

#print axioms Extra.receive
#print axioms Quiet.result

end GapStudy.ThreeSort.Local.Obj.Lab

