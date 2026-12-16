import ZThree.CommonRay

/-! The graph-valued part of a reply after forgetting the
particular supplier. It still contains the exact low composites
and the position of every old family base. -/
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

structure Carried (t : History.TrueArithmetic M) (d : Obj D) (k : M.N) (w : Obj D) : Prop where
  numeric : Reply (digits D t) (sheet d) k (sheet w)
  points : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    pos w (Arith.Moves.φ (digits D t) k i)=pos d i
  rejoin : ∀ i : (digits D t).N, Arith.Moves.on (digits D t) (sheet d) i →
    i < Arith.Moves.P (digits D t) k → hot (digits D t) (sheet d) i →
    rayAt w (Arith.Moves.e (digits D t) (sheet d) i) (Arith.Moves.φ (digits D t) k i)=J d i
  columns : NewPoints t d k w

structure Travel (t : History.TrueArithmetic M) (v : Generic W K P)
    (d : Obj D) (k : M.N) (w : Obj D) : Prop extends Carried t d k w where
  entry : Paint t v d
  exit : Paint t v w
  old : W.has d
  present : W.has w

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_Carried (d : Datum H τ x) (k : Numeric H τ a) (w : Datum H τ y) :
    Ground H τ (fun z => Carried t (x z) (a z) (y z)) := by
  have h : Ground H τ (fun z =>
      Reply A (sheet (x z)) (a z) (sheet (y z)) ∧
      (∀ i, Arith.Moves.on A (sheet (x z)) i →
        pos (y z) (Arith.Moves.φ A (a z) i)=pos (x z) i) ∧
      (∀ i : (A).N, Arith.Moves.on A (sheet (x z)) i →
        i < Arith.Moves.P A (a z) → hot A (sheet (x z)) i →
        rayAt (y z) (Arith.Moves.e A (sheet (x z)) i) (Arith.Moves.φ A (a z) i)=J (x z) i) ∧
      NewPoints t (x z) (a z) (y z)) := by lab_form
  exact Ground.cast h fun _ _ =>
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.numeric,h.points,h.rejoin,h.columns⟩⟩

theorem Result.carried (q : Result t v d k u w) (h : SuppliesBoard t d k u)
    (H : Gauge W K P G) (p : Board t u) (m : W.has u) (b : W.has w) :
    Carried t d k w := by
  refine ⟨q.step.reply,fun _ => q.icon_all h,?_,q.new⟩
  intro i v l a
  have e := h.supply.low.relay _ v l a
  have s := q.common.ray p q.paint.base H m b e (h.gate.strict v h.gate.cut l)
  exact s.symm.trans (h.graphs _ v l a)

theorem Result.travel (q : Result t v d k u w) (h : Challenge t v G θ d k u)
    (e : Plays t H v θ) (p : Paint t v d) (m : W.has d) (b : W.has w) :
    Travel t v d k w :=
  ⟨q.carried h.boundary H (h.paint p.base m e).base (h.owned p.base m H) b,p,q.paint,m,b⟩

theorem Cert.carries (q : Cert v G θ c r d) (h : Challenge t v G θ d k u)
    (e : Plays t H v θ) (m : W.has c) :
    ∃ w, Travel t v d k w ∧ Cert v G θ c r w := by
  obtain ⟨w,k,l⟩ := q.reply h e m
  exact ⟨w,k.travel h e (q.paint e m) (q.owned H m) (l.owned H m),l⟩

#print axioms Result.travel
#print axioms Cert.carries
end GapStudy.ThreeSort.Local.Obj.Lab
