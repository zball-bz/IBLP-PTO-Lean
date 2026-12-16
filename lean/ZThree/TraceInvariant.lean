import ZThree.TraceAnswer

/-! Invariants on traces are proved by strong induction in the
original number domain. The forcing names may contain ground
parameters and the already computed gamma predicate. -/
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

variable {v : Generic W K P} {θ : Query} {c r L : Obj D}
    {Q : Obj D → Prop}

theorem Datum.supported (p : Datum H τ x) (m : v.Supported (OneArg D) Q) :
    v.Supported τ (fun z => Q (x z)) := by
  obtain ⟨F,h,d⟩ := m
  refine ⟨fun z => F (x z),?_,fun _ a => d _ (.one (p.owned _ a))⟩
  exact p.fst.price (R:=fun (z : X × Obj D) y => F y z.2)
    (h.comp ((Subst.one (Mark.snd _ _)).bind (Mark.snd _ _).fst))

theorem state_support (H : Gauge W K P G) (m : v.Supported (OneArg D) Q)
    (q : W.has w) : v.Supported (OneArg D) (fun z => Q (state w (digit z))) := by
  have d := cert_state (H:=H) (Datum.var (τ:=OneArg D) (x:=id) rfl).fst (Datum.snd _ _).digit
  exact (d.supported m).comp ((Subst.one (Mark.const q)).bind (Mark.id _))

theorem paid_move (h : Fault t v G θ c r d w) (f : Defends v G θ c r w)
    {n : (A).N} (m : n < depth w) :
    Requested t v G θ c (state w (n+1)) (block w (n+1)) (supplier w (n+1)) ∧
    Update t v c r (state w (n+1)) (block w (n+1)) (supplier w (n+1)) (state w n) :=
  let l := h.2.2.1 n m
  ⟨Call.requested l.1 ((Paid.trace h.1).mpr f),l.2⟩

theorem at_failure (H : Gauge W K P G) (h : Fault t v G θ c r d w)
    (m : Defends v G θ c r w) (b : Workspace v c) (k : Obj.before w c)
    (d' : v.Supported (OneArg D) Q)
    (s : ∀ x, Obj.before x c → Q x → Good t G x)
    (n : ∀ x, Obj.before x c → Q x → ∀ k u, Requested t v G θ c x k u →
      Answerable t v c r x k u)
    (p : ∀ x, Obj.before x c → Q x → ∀ k u y, Requested t v G θ c x k u →
      Obj.before y c → Update t v c r x k u y → Q y) :
    ¬Q d := by
  have l (i : M.N) : before (state w i) c := by
    obtain ⟨S,rfl,_,o⟩ := b.selected.stage
    exact (before_ordinal _ _).mpr (state_inside o ((before_ordinal _ _).mp k) _)
  have a : ∀ i : (A).N, i ≤ depth w → ¬Q (state w i) := by
    have tq : Datum H (extra (OneArg D)) (fun z => natObj D (depth z.1)) :=
      cert_depth (Datum.var (x:=id) (τ:=OneArg D) rfl).fst
    have g := Numeric.le t (Datum.snd H (OneArg D)).digit tq
    have j := Scope.lower b.present k
    have y := (g.supported v θ (Mark.const H.numbers.zero)).comp
      ((Subst.one (Mark.const j)).bind (Mark.id _))
    refine strong_supported t (y.imp (state_support H d' j).neg) ?_
    intro i ih li z
    rcases zero_or_next i with rfl|⟨i,rfl⟩
    · rcases h.2.2.2 with r|⟨u,r⟩
      · exact r (s _ (l _) z)
      exact r (n _ (l _) z _ _ (Call.requested u ((Paid.trace h.1).mpr m)))
    have c := (next_le A i _).mp li
    obtain ⟨q,h'⟩ := paid_move h m c
    have w' := add_one A i
    erw [w'] at q h'
    exact ih i (succ_gt _) c.le (p _ (l _) z _ _ _ q (l _) h')
  exact fun k => a _ le_rfl (h.2.1.symm ▸ k)

#print axioms at_failure
end GapStudy.ThreeSort.Local.Obj.Lab
