import ZThree.TraceDefense

/-! Strict rank comparison on all active vertices. The proof is
an internal numerical induction on the later vertex, with the
entire board as an old parameter. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {v : Generic W K P} {c r : Obj D} {m n l : (digits D t).N}

theorem Lower.trans (p : Lower d u) (q : Lower u s) : Lower d s :=
  ⟨p.1,q.2.imp_right (Obj.trans (p.2.resolve_left q.1))⟩

theorem Lower.ne (p : Lower d u) : d≠u := by
  rintro rfl
  exact irrefl _ (p.2.resolve_left p.1)

def Rises (d : Obj D) (m n : (A).N) :=
  Lower (pos d m) (pos d n) ∨
    pos d m=pos d n ∧ Arith.Moves.slot A (sheet d) m < Arith.Moves.slot A (sheet d) n

theorem cert_Rises [_root_.Countable M.R] [_root_.Countable M.F]
    (d : Datum H τ x) (m : Numeric H τ a) (n : Numeric H τ b) :
    Ground H τ (fun z => Rises t (x z) (a z) (b z)) := by
  unfold Rises
  lab_form

variable {t}

theorem Rises.trans (p : Rises t d m n) (q : Rises t d n l) : Rises t d m l := by
  rcases p with p|⟨p,z⟩ <;> rcases q with q|⟨q,u⟩
  · exact .inl (p.trans q)
  · exact .inl (q ▸ p)
  · exact .inl (p.symm ▸ q)
  exact .inr ⟨p.trans q,z.trans u⟩

theorem Rises.fresh (p : Rises t d m n) (h : Arith.Moves.slot A (sheet d) n=0) :
    Lower (pos d m) (pos d n) :=
  p.resolve_right fun q => (zero_bound A _).not_gt (q.2.trans_eq h)

theorem Board.edge_rank (s : Board t d) (o : Ordered t d)
    (h : edge A (sheet d) m n) : Rises t d m n := by
  by_cases b : Arith.Moves.slot A (sheet d) n=0
  · exact .inl ((o _ _ h).1 b)
  have a := (s.live.1.stem.follow _ _ h).resolve_left b
  exact .inr ⟨(o _ _ h).2 b,(succ_gt _).trans_eq a.symm⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Board.rank (s : Board t d) (o : Ordered t d) (H : Gauge W K P G) (p : W.has d)
    (a : Arith.Moves.on A (sheet d) m) (b : Arith.Moves.on A (sheet d) n) (k : m < n) :
    Rises t d m n := by
  have h : ∀ j, ∀ i, Arith.Moves.on A (sheet d) i → Arith.Moves.on A (sheet d) j →
      i < j → Rises t d i j := by
    refine numeric1 t H (Q:=fun u j => ∀ i, Arith.Moves.on A (sheet u) i →
      Arith.Moves.on A (sheet u) j → i < j → Rises t u i j) p ?_ ?_
    · lab_form
    intro j ih i u v l
    have e := s.live.1.stem.parent j v ((zero_bound _ _).trans_lt l)
    have r := s.edge_rank o e
    rcases (s.live.1.stem.tight _ _ _ e u l).eq_or_lt with f|f
    · exact f.symm ▸ r
    exact (ih _ e.2.2.1 _ u e.1 f).trans r
  exact h n m a b k

#print axioms Board.rank
end GapStudy.ThreeSort.Local.Obj.Lab
