import PanelJoin.Append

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


/-! Local closure under the actual formula defining Γ. The displayed
old board is quantified through its certificate. This bounds the
witness even when the previous rank belongs to the endpoint. -/

variable {R : Obj D → Obj D → Prop}
abbrev TwoArg (D : Basis M) := extra (OneArg D)

theorem support_pair (H : Gauge W K P G) (v : Generic W K P)
    (h : Ground H (TwoArg D) (fun z => R z.1 z.2)) :
    v.Supported (TwoArg D) (fun z => R z.1 z.2) :=
  h.supported v (.eq 0 0) (Mark.const H.numbers.zero)

theorem support_pair_two (H : Gauge W K P G) (v : Generic W K P)
    {B : Obj D → Obj D → Obj D → Obj D → Prop} (x : W.has c) (y : W.has r)
    (h : Ground H (extra (extra (TwoArg D))) (fun z => B z.1.2 z.2 z.1.1.1 z.1.1.2)) :
    v.Supported (TwoArg D) (fun z => B c r z.1 z.2) := by
  have a := h.supported v (.eq 0 0) (Mark.const H.numbers.zero)
  exact a.comp ((((Subst.one (Mark.id W).fst).bind (Mark.snd W (OneArg D))).bind (Mark.const x)).bind (Mark.const y))

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem permit_more (p : Plays t H v θ) (b : Workspace v i) (m : Here j) (h : W.has c)
    (a : Cert v G θ c r d) (e : R d s) (w0 : W.has s) (f : Paint t v s)
    (l : RoomFor t i j s) (z : v.Supported (TwoArg D) (fun z => R z.1 z.2))
    (safe : ∀ d s, Cert v G θ c r d → W.has s → Paint t v s → R d s →
      Extra t c r d s ∧ Good t G s)
    (move : ∀ d s, Cert v G θ c r d → W.has s → Paint t v s → R d s →
      ∀ k u, Challenge t v G θ s k u → ∀ w, Got t v d k u w → Cert v G θ c r w →
        ∃ y, W.has y ∧ Result t v s k u y ∧ R w y) :
    Cert v G θ i j s := by
  refine defend p b m w0 f l (Q:=Shown v G θ c r R) ⟨_,a,e⟩
    (shown_support H h a.index z) ?_ ?_
  · rintro _ u x _ ⟨_,q,g⟩
    exact (safe _ _ q u x g).2
  rintro s0 ws g _ ⟨d0,l0,k0⟩ k u q0
  obtain ⟨w,way,pay⟩ := (safe _ _ l0 ws g k0).1.receive g q0 p ws l0
  obtain ⟨y,wy,r0,z0⟩ := move _ _ l0 ws g k0 k u q0 w way pay
  exact ⟨y,wy,r0,.inl ⟨w,pay,z0⟩⟩

theorem permit_quiet (p : Plays t H v θ) (b : Workspace v i) (m : Here j) (h : W.has c)
    (a : Cert v G θ c r d) (e : R d s) (w0 : W.has s) (f : Paint t v s)
    (l : before c i ∨ c=i ∧ mem r j) (z : v.Supported (TwoArg D) (fun z => R z.1 z.2))
    (safe : ∀ d s, Cert v G θ c r d → W.has s → Paint t v s → R d s →
      Quiet t c r d s ∧ Good t G s)
    (move : ∀ d s, Cert v G θ c r d → W.has s → Paint t v s → R d s →
      ∀ k u, Challenge t v G θ s k u → ∀ w, Got t v d k u w → Cert v G θ c r w →
        ∃ y, W.has y ∧ Paint t v y ∧ R w y ∧ Step A (sheet s) k (sheet u) (sheet y)) :
    Cert v G θ i j s := by
  refine permit_more p b m h a e w0 f ((safe _ _ a w0 f e).1.room H f w0 m l) z
    (fun x y a w p r => ⟨(safe _ _ a w p r).1.1,(safe _ _ a w p r).2⟩) ?_
  intro x y g wy py e0 k u q w got cert
  obtain ⟨v,wv,pv,r0,f⟩ := move x y g wy py e0 k u q w got cert
  exact ⟨v,wv,(safe _ _ g wy py e0).1.result (safe _ _ cert wv pv r0).1 got pv f,r0⟩

#print axioms permit_quiet

end GapStudy.ThreeSort.Local.Obj.Lab
