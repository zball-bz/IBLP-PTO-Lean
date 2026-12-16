import ZThree.PhysicalDefense

/-! Preservation under every physical reply and change of the
external rank. All computations in a challenge are on the actual
boards, so changing the external bound does not change the choice
of an interior supplier. -/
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

variable [_root_.Countable M.R] [_root_.Countable M.F]
    {v : Generic W K P} {θ : Query} {c r b' r' : Obj D} {k : M.N}

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Cert.index (p : Cert v G θ c r d) : Here r := by
  obtain ⟨_,_,h,_⟩ := p
  exact h.facts.2.1

omit [_root_.Countable M.R] [_root_.Countable M.F] in
theorem Cert.support (H : Gauge W K P G) (v : Generic W K P) (θ : Query)
    (c' : W.has c) (j : Here r) :
    v.Supported (OneArg D) (Cert v G θ c r) := by
  have d := (Datum.var (H:=H) (x:=id) (τ:=OneArg D) rfl).fst.fst
  have i := (Datum.snd H (OneArg D)).fst
  have y := Datum.snd H (extra (OneArg D))
  have u := (cert_Cert d i y).supported v θ (Mark.const H.numbers.zero)
  have p : Subst W (OneArg D) (extra (extra (OneArg D))) (fun z => ((c,r),z)) :=
    ((Subst.one (Mark.const c')).bind (Mark.const (Scope.down H.numbers.omega j))).bind (Mark.id W)
  have h := u.comp p
  dsimp only [Function.comp_apply,id] at h
  exact h

theorem Cert.next (a : Cert v G θ c r d) (p : Plays t H v θ) (h : W.has c)
    (q : Challenge t v G θ d k u) (l : Result t v d k u w) (m : W.has w) :
    Cert v G θ c r w := by
  have y := a.literal p h
  have z := a.owned H h
  have e := a.paint p h
  have b := a.room p h
  have t := l.bound q p e z m y.space y.slot b
  exact l.paint.win (y.after p (q.render p e z b)
    (l.paint.display_in H m y.space t) (l.render q p e z m y.space y.slot b))

theorem Cert.rebound (a : Cert v G θ c r d) (p : Plays t H v θ) (h : W.has c)
    (b : Workspace v b') (j : Here r') (l : RoomFor t b' r' d) :
    Cert v G θ b' r' d := by
  refine defend p b j (a.owned H h) (a.paint p h) l (Q:=Cert v G θ c r)
    a (Cert.support H v θ h a.index) (fun _ _ _ _ e => e.good p h) ?_
  intro x _ _ _ e k u q
  obtain ⟨w,y,z⟩ := e.reply q p h
  exact ⟨w,z.owned H h,y,.inl z⟩

theorem Cert.higher (a : Cert v G θ c r d) (p : Plays t H v θ) (h : W.has c)
    (b : Workspace v b') (j : Here r') (m : before c b') :
    Cert v G θ b' r' d :=
  a.rebound p h b j ((a.room p h).higher m _)

#print axioms Cert.next
#print axioms Cert.rebound
end GapStudy.ThreeSort.Local.Obj.Lab
