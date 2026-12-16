import ZThree.PaintRecover

/-! Structural order and upper bounds on honest labels. All
order comparisons use the canonical ground order. -/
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
    {m n : (digits D t).N}

theorem Paint.actual (p : Paint t v d) (a : Arith.Moves.on A (sheet d) m) :
    pos d m≠top D := fun e => top_not_position v (e ▸ p.selected _ a)

theorem Paint.ordered (p : Paint t v d) : Ordered t d := by
  intro i j k
  have s := p.sorted _ _ k
  exact ⟨fun f => ⟨p.actual k.left,Or.inr (s.1 f)⟩,s.2⟩

theorem Paint.roundtrip (p : Paint t v d) (c : Obj D) : actualCode c (display c d)=d :=
  p.base.recover (fun _ => p.actual) _

theorem Paint.position_edge (p : Paint t v d) (h : edge A (sheet d) m n) :
    before (pos d m) (pos d n) ∨ pos d m=pos d n := by
  by_cases e : Arith.Moves.slot A (sheet d) n=0
  · exact .inl ((p.sorted _ _ h).1 e)
  exact .inr ((p.sorted _ _ h).2 e)

theorem Paint.hot_earlier (p : Paint t v d) (b : RoomFor t c r d)
    (k : Arith.Moves.on A (sheet d) m) (a : hot A (sheet d) m) :
    before (pos d m) c :=
  (b.arrows _ k a).bound (p.relay _ k a).first

theorem RoomFor.upper (p : RoomFor t c r d) (a : Arith.Moves.on A (sheet d) m) :
    before (pos d m) c ∨ pos d m=c :=
  (p.ranks _ a).imp_right And.left

theorem RoomFor.old (p : RoomFor t c r d) (a : Arith.Moves.on A (sheet d) m)
    (k : pos d m≠c) : before (pos d m) c := (p.upper a).resolve_right k

theorem RoomFor.bound (p : RoomFor t c r d) (a : Arith.Moves.on A (sheet d) m)
    (k : pos d m=c) : mem (natObj D (Arith.Moves.slot A (sheet d) m)) r :=
  ((p.ranks _ a).resolve_left fun q => irrefl _ (k ▸ q)).2

theorem RoomFor.next (p : RoomFor t c r d) (r' : Obj D) (m : Sub r r') :
    RoomFor t c r' d :=
  ⟨fun _ h => (p.ranks _ h).imp_right (fun e => ⟨e.1,m _ e.2⟩),p.arrows⟩

theorem RoomFor.higher (p : RoomFor t c r d) (h : before c u) (r' : Obj D) :
    RoomFor t u r' d :=
  ⟨fun _ k => .inl ((p.upper k).elim (fun v => trans v h)
    (fun e => e.symm ▸ h)),fun _ g j => (p.arrows _ g j).up h⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Paint.nonlater (p : Paint t v d) (H : Gauge W K P G) (u : W.has d)
    (a : Arith.Moves.on A (sheet d) m) (b : Arith.Moves.on A (sheet d) n) (z : m ≤ n) :
    before (pos d m) (pos d n) ∨ pos d m=pos d n := by
  rcases z.eq_or_lt with rfl|l
  · exact .inr rfl
  exact (p.base.rank p.ordered H u a b l).imp
    (fun k => k.2.resolve_left (p.actual b)) And.left

theorem Paint.fresh (p : Paint t v d) (H : Gauge W K P G) (u : W.has d)
    (a : Arith.Moves.on A (sheet d) m) (b : Arith.Moves.on A (sheet d) n)
    (z : m < n) (q : Arith.Moves.slot A (sheet d) n=0) :
    before (pos d m) (pos d n) :=
  ((p.base.rank p.ordered H u a b z).fresh q).2.resolve_left (p.actual b)

theorem Paint.before_hot (p : Paint t v d) (H : Gauge W K P G) (u : W.has d)
    (b : RoomFor t c r d) (a : Arith.Moves.on A (sheet d) m)
    (j : Arith.Moves.on A (sheet d) n) (k : hot A (sheet d) n) (z : m ≤ n) :
    before (pos d m) c := by
  have e := p.hot_earlier b j k
  exact (p.nonlater H u a j z).elim (fun t => trans t e) (fun t => t.symm ▸ e)

#print axioms Paint.before_hot
end GapStudy.ThreeSort.Local.Obj.Lab
