import PanelJoin.Extra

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


/-! Extend one mark, keeping any additional unmarked suffix. -/
def Fits (t : History.TrueArithmetic M) (d : Obj D) (n : M.N) (c : Obj D) :=
  (Arith.Moves.slot (digits D t) n (nxt (digits D t) (sheet d))=0 →
    before (pos d (tip (digits D t) (sheet d))) c) ∧
  (Arith.Moves.slot (digits D t) n (nxt (digits D t) (sheet d))≠0 →
    pos d (tip (digits D t) (sheet d))=c)

theorem Appended.follows (a : Appended t d n c h s) (b : Board t d)
    (f : Fits t d n c) : Follows t s (tip A (sheet d)) (nxt A (sheet d)) := by
  unfold Follows
  erw [a.label,a.old.positions _ b.live.1.stem.top,a.code]
  exact f

theorem Appended.extra (a : Appended t d n c h s)
    (e : natObj D (Arith.Moves.slot A n (nxt A (sheet d)))=j) : Extra t c j d s :=
  ⟨a.old,a.label,by erw [a.code];exact e⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem Appended.paint (a : Appended t d n c h s) (p : Plays t H v θ) (wc : W.has c)
    (x0 : Cert v G θ c j d) (ws : W.has s) (f : Fits t d n c)
    (last : hot A n (nxt A (sheet d)) →
      Pass v (pos s (Arith.Moves.e A n (nxt A (sheet d))))
        (pos s (Arith.Moves.p A n (nxt A (sheet d)))) c h ∧
      AllBelow (pos s (rho A n (nxt A (sheet d)))) (rayAt s (rho A n (nxt A (sheet d)))
        (nxt A (sheet d)))) : Paint t v s := by
  have b := x0.paint p wc
  refine a.old.paint b H a.base (x0.owned H wc) ws ?_ (a.follows b.base f) (r:=j) ?_ ?_
  · erw [a.label];exact (x0.basis wc).selected
  · erw [a.label];exact x0.room p wc
  erw [a.code,a.label]
  intro l
  erw [a.link l];exact last l

theorem attach_cold (p : Plays t H v θ) (wc : W.has c) (x0 : Cert v G θ c j d)
    (a : Silent A (sheet d) n) (f : Fits t d n c)
    (e : natObj D (Arith.Moves.slot A n (nxt A (sheet d)))=j) :
    ∃ s, W.has s ∧ Paint t v s ∧ Quiet t c j d s ∧ sheet s=n := by
  obtain ⟨s,l,h⟩ := append_board H (x0.owned H wc) (x0.paint p wc).base wc H.numbers.zero
    a.tack a.ready a.norm
  exact ⟨s,l,h.paint p wc x0 l f (fun y => (a.idle y).elim),
    ⟨h.extra e,by erw [h.code];exact a.idle⟩,h.code⟩

#print axioms attach_cold

end GapStudy.ThreeSort.Local.Obj.Lab
