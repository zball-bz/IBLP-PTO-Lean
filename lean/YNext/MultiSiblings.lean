import YNext.MultiLeafCall
import YNext.MultiSolve

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}

open Arith.Moves.Siblings


/-! A positive number of siblings rules out a starting master.
The induction consumes one top coordinate per sibling and one
final coordinate for the underlying long row. -/

theorem read_siblings (z : Game T R) (b : Fin (m+1)) (p : Reserve A (d₀+1)) :
    ReadsTail T R d₀ b A := by
  induction d₀ generalizing A with
  | zero =>
    intro s i a v o _ u
    exact a.three z v.1 o u p
  | succ d₀ ih =>
    intro s i a v o c u
    obtain ⟨δ,l,x⟩ := z.lock s
    have lo := (framed_low x.rich a.1).mp l
    have q := lo.allows a.1 v.1.edge.left
    rw [u] at q
    obtain ⟨C,y,r⟩ := p.next q
    have cont := c (Nat.succ_pos _)
    have d : LastPair s i :=
      ⟨v.1.edge,v.1.slot,v.1.cold,lt_of_le_of_ne (zero_bound _ _) (fun e => cont (o e.symm)),cont⟩
    obtain ⟨s₁,e,w,u₁,_⟩ := d.compress a z u lo y
    have f : Plant (d₀+1) B.A (sheet s₁) i := by rw [e.same];exact v
    obtain ⟨t,b₀,g,h⟩ := (ih r).visit z w f.previous
      (fun i₀ => e.last.pos.ne' i₀ |>.elim) (fun _ => e.last.cont) u₁ (y.later b)
    have k := (f.duet e.last.cont).usual (Siblings.silent f.previous).ready.1
    rw [←b₀] at k
    have result := h.single z k (leaf_call z x lo u y e u₁ f b₀ g)
    rw [b₀,(Siblings.written f.1.live _ _).rows,e.same] at result
    exact result

theorem Clear.add_cluster (a : Clear T R s) (z : Game T R)
    (t : Plant d₀ B.A (sheet s) i) (o : i=0 → start B.A (sheet s) i)
    (c : 0<d₀ → ¬start B.A (sheet s) i) (u : stamp m s i=atTop b A 0)
    (p : Reserve A (d₀+1)) (l : Later b A U) :
    ∃ d, sheet d=cluster d₀ B.A (sheet s) i ∧ Added s d U ∧ Clear T R d :=
  (read_siblings z b p).visit z a t o c u l

theorem crown_later {c : Fin (m+1)} (h : b< c) : Later b (high B) (crown B c 0) :=
  ⟨rfl,rfl,Allows.high_at _,Moment.fee_lt.mpr (.inl h)⟩

theorem Clear.visible (a : Clear T R s) (z : Game T R)
    (t : Plant (Dimension.extra B) B.A (sheet s) i)
    (o : 0< i) (c : ¬start B.A (sheet s) i)
    (u : stamp m s i=crown B b 0) {v : Fin (m+1)} (p : b<v) :
    ∃ d, sheet d=cluster (Dimension.extra B) B.A (sheet s) i ∧
      Added s d (crown B v 0) ∧ Clear T R d :=
  a.add_cluster z t (fun e => (o.ne' e).elim) (fun _ => c) u (Reserve.full B) (crown_later p)

#print axioms read_siblings
#print axioms Clear.add_cluster
#print axioms Clear.visible
end
end YNext.Inside.Language.Multi
