import YNext.LimitedCopies

/-! Spend one ordinary digit per successive stair. No choice of
fresh ordinal is needed in this last band. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}

variable {H : Moment B (m+1)}

open Tables (level landing)
variable {a t h₀ : ℕ}

theorem last_before (B : Case n) (m : ℕ) (l : t≤h₀) (j : Fin 3) :
    lastPlace B m t j≤horizon B m h₀ := by
  rcases l.lt_or_eq with e|rfl
  · exact (Moment.early_digit (a:=lastPlace B m t j) (b:=horizon B m h₀)
      rfl rfl (Clock.small_strict B e)).le
  exact (same_tail B m (t+1)).monotone (show j≤2 by omega)

theorem last_adj (B : Case n) (m t : ℕ) :
    Adj (lastPlace B m t 0) (lastPlace B m t 1) :=
  ⟨rfl,.inl ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem last_up (B : Case n) (m t : ℕ) :
    Promote (lastPlace B m t 1) (lastPlace B m (t+1) 0) :=
  ⟨rfl,rfl,Clock.small_strict B (Nat.lt_succ_self t)⟩

def baseSeat (s : B.O) (a : ℕ) :=
  sealedAt B.A (sheet s) (Arith.diagram B.A (landing a))
def baseLong (s : B.O) (a : ℕ) :=
  threeRow B.A (baseSeat s a) (tip B.A (sheet s))

theorem Platform.triple (p : Platform s a) (v : Lawful m s) :
    Triple B.A (baseSeat s a) (tip B.A (sheet s)) := by
  obtain ⟨d,e,_⟩ := v.extend ((p.seat v).stair.tack v.stem)
    ((p.seat v).stair.silent v.live p.cold).ready (emptyTag B m)
  rw [show baseSeat s a=sheet d from e.symm]
  exact p.join_three v e

theorem Platform.content (p : Platform s a) (v : Lawful m s) :
    pile B.A (baseSeat s a) (baseLong s a)=Arith.diagram B.A (level (a+1)) := by
  obtain ⟨d,e,_⟩ := v.extend ((p.seat v).stair.tack v.stem)
    ((p.seat v).stair.silent v.live p.cold).ready (emptyTag B m)
  unfold baseLong
  rw [show baseSeat s a=sheet d from e.symm]
  exact p.join_table v e

theorem Platform.read_stairs (p : Platform s a) (v : Clear T R s)
    (u : stamp m s (tip B.A (sheet s))=lastPlace B m 0 0)
    (z : CapGame T R (horizon B m h₀)) (l : t≤h₀) :
    ∃ d, Clear T R d ∧ stamp m d (tip B.A (sheet d))=lastPlace B m t 1 ∧
      Previous B.A (baseSeat s a) (baseLong s a) (Arith.number B.A t) (sheet d) := by
  induction t with
  | zero =>
    obtain ⟨d,q,h,c⟩ := v.seal_at z rfl (last_adj B m 0) rfl (last_before B m l 1)
      (p.seat v.1) u
    exact ⟨d,c,h.tip,.inl ⟨rfl,q⟩⟩
  | succ t ih =>
    obtain ⟨d,w,e,q⟩ := ih (Nat.le_of_succ_le l)
    obtain ⟨f,g,_,y,r⟩ := w.switch_slot z w.1.stem.top (by rw [e];rfl)
      (U:=lastPlace B m (t+1) 0) (by rw [e];exact last_up ..) rfl
    have cont : ¬start B.A (sheet s) (tip B.A (sheet s)) :=
      p.openPath _ v.1.stem.top (p.first.lt.trans_le (v.1.stem.max _ p.first.right)) le_rfl
    obtain ⟨i,j,k,x,b,a₀⟩ := Tables.repeat_stair (p.seat v.1) (p.triple v.1) cont q
    have t₀ : sheet f=promoted B.A (sheet d) 0 := g
    rw [←t₀] at b a₀
    obtain ⟨h,n₀,t₁,w₀⟩ := r.seal_at z rfl (last_adj B m (t+1)) rfl (last_before B m l 1) b y
    refine ⟨h,w₀,t₁.tip,?_⟩
    rw [n₀]
    rw [add_one] at a₀
    exact a₀

theorem child_good (T : Case.Table B) (d h : ℕ) (p : d<n) :
    T.good (Arith.diagram B.A (IBLP.op (IBLP.Shift.Bands.X d) (h+2))) := by
  obtain ⟨R,z⟩ := limited_game T (d+1) (by omega) (by omega) (h+1)
  obtain ⟨s,v,t,u⟩ := z.mark d rfl rfl rfl (last_before B (d+1) (Nat.zero_le _) 0)
  obtain ⟨f,w,_,q⟩ := t.read_stairs v u z le_rfl
  have a := q.table (t.triple v.1).live
  rw [Tables.result_at B.A d h _ _ (t.content v.1)] at a
  exact a ▸ w.good

#print axioms Platform.read_stairs
#print axioms child_good
end
end YNext.Inside.Language
