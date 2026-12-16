import PanelJoin.Question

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


/-! The set-valued counterpart of the numerical Receipt. A
receipt retains the original actual positions, including a possible
endpoint, and exact composite equalities below the cut. -/
structure Passage (t : History.TrueArithmetic M) (v : Generic W K P)
    (d : Obj D) (k : M.N) (w : Obj D) : Prop where
  numeric : Receipt (digits D t) (sheet d) k (sheet w)
  entry : Paint t v d
  exit : Paint t v w
  old : W.has d
  present : W.has w
  points : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    pos w (Arith.Moves.φ (digits D t) k i)=pos d i
  rejoin : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    i<Arith.Moves.P (digits D t) k → hot (digits D t) (sheet d) i →
    rayAt w (Arith.Moves.e (digits D t) (sheet d) i) (Arith.Moves.φ (digits D t) k i)=J d i
  prior : Arith.Moves.P (digits D t) k < nxt (digits D t) (sheet d) → Travel t v d k w

structure Got (t : History.TrueArithmetic M) (v : Generic W K P)
    (d : Obj D) (k : M.N) (u w : Obj D) : Prop extends Passage t v d k w where
  low : LowCopy (digits D t) k (sheet d) (sheet u) (sheet w)
  copy : Copies t k u w

variable [_root_.Countable M.R] [_root_.Countable M.F]
namespace Joined
variable (a0 : Joined t d s) (p0 : Paint t v d) (p1 : Paint t v s)
    (q0 : Challenge t v G θ s k u) (p : Plays t H v θ) (wd : W.has d) (ws : W.has s)
local notation "N" => nxt A (sheet d)
local notation "L" => Arith.Moves.P A k

include a0 p0 p1 q0 p wd ws

theorem at_root (z : L=N) : Got t v d k u u := by
  have y := q0.boundary
  have b := p0.base.live.1.stem
  have x := q0.paint p1.base ws p
  have l := q0.owned p1.base ws H
  have r := a0.numeric.prior y.gate p0.base.live p1.base.live.1 x.base.live z.le
    (fun h => (h.ne z).elim) (fun _ => y.supply)
  refine ⟨⟨r,p0,x,wd,l,?_,?_,fun h => (h.ne z).elim⟩,
    fun _ _ => Identical.refl ..,fun _ _ _ => ⟨rfl,fun _ => rfl⟩⟩
  · intro i h
    exact (y.points i (a0.numeric.inOld b h) ((b.below h).trans_eq z.symm)).trans (a0.positions _ h)
  intro i h e g
  have c := (a0.numeric.node b h).hot h
  have k0 := y.graphs i (a0.numeric.inOld b h) e (c.mp g)
  have t0 := (zero_bound _ _).trans_lt (p0.base.live.1.link _ h g).pLt
  erw [a0.numeric.early.e t0 (b.below h),a0.relays _ h g] at k0
  exact k0

omit p ws [_root_.Countable M.R] [_root_.Countable M.F] in
theorem from_reply (l : L<N) (f : Result t v d k u w)
    (a : Travel t v d k w) : Got t v d k u w := by
  have b := a0.numeric.prior q0.boundary.gate p0.base.live p1.base.live.1 f.paint.base.live l.le
    (fun _ => a.numeric) (fun t => (l.ne t).elim)
  exact ⟨⟨b,p0,f.paint,wd,a.present,a.points,a.rejoin,fun _ => a⟩,f.step.low,f.copy⟩

omit p0 wd in
theorem receive
    (cert : Cert v G θ (pos s N) (natObj D (Arith.Moves.slot A (sheet s) N)) d) :
    ∃ w, Got t v d k u w ∧
      Cert v G θ (pos s N) (natObj D (Arith.Moves.slot A (sheet s) N)) w := by
  have z := q0.boundary.gate
  have h := p1.base.live.1.stem.max _ z.cut
  erw [a0.numeric.endAt] at h
  have e := Scope.lower ws (p1.base.pos_lt a0.numeric.last.right)
  have w0 := cert.owned H e
  have v0 := cert.paint p e
  rcases h.eq_or_lt with a|l
  · exact ⟨u,a0.at_root v0 p1 q0 p w0 ws a,Joined.on_root q0 a⟩
  have y := a0.old v0.base q0 l
  obtain ⟨x,m,b⟩ := cert.reply y p e
  have g := m.travel y p v0 w0 (b.owned H e)
  exact ⟨x,a0.from_reply v0 p1 q0 w0 l m g,b⟩

#print axioms receive
end Joined

end GapStudy.ThreeSort.Local.Obj.Lab
