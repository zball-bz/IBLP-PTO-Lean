/-
Adapted from OneYTruth/BareGap/Active.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WSpan

/-! Specialize the three scheduling equations to the active interval. The malformed candidates outside it have no children. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
namespace Clips
open Windowed
open Schedule.Blocks (lead early oldChild oldSame matchOld first_iff)
variable {B : Base} {n : Limit B.H} {s t u v : Sym 0 B} {i j : Ix 0 B} {R : History 0 B}
noncomputable section

namespace Solution
variable (h : Solution n R)
include h

theorem truth (i : Ix 0 B) (a : valid n i) (n d : Number B) (f g : Obj B) :
    letI := numOrder B.H
    let J := prev R (time i (zNum B.H) d)
    value R i n d f g ↔ EvalBody B.H i n d f g (same J) (member J) (value J i) := by
  letI := numOrder B.H
  let J := prev R (time i (zNum B.H) d)
  refine (h.rows (time i (zNum B.H) d) _ a).trans ?_
  change ((zNum B.H = zNum B.H ∧ first J i d (syntaxKey B n f g)) ∨
    (zNum B.H = one B ∧ _) ∨ (zNum B.H = two B ∧ _)) ↔ _
  simp only [zero_ne_one,zero_ne_two,true_and,false_and,or_false,first,syntaxKey_eq,
    and_assoc]
  exact ⟨fun ⟨_,_,_,rfl,rfl,rfl,u⟩ => u,fun u => ⟨_,_,_,rfl,rfl,rfl,u⟩⟩

theorem children (s t : Sym 0 B) (b : valid n t.1) : child R s t ↔ assign R s t := by
  letI := numOrder B.H
  let J := prev R (time t.1 (one B) (zNum B.H))
  have e : value J t.1 = value R t.1 := by
    funext n d f g
    exact propext (and_iff_right (show time t.1 (zNum B.H) d <
      time t.1 (one B) (zNum B.H) from Prod.Lex.lt_iff.mpr (.inr ⟨rfl,
      Prod.Lex.lt_iff.mpr (.inl (lt_one B))⟩)))
  refine (h.rows (time t.1 (one B) _) _ b).trans ?_
  change ((one B = zNum B.H ∧ _) ∨ (one B = one B ∧ second J t.1 (childKey s t.2)) ∨
      (one B = two B ∧ _)) ↔ _
  simp only [(zero_ne_one B).symm,one_ne_two,true_and,false_and,or_false,false_or,
    second,childKey_eq,and_assoc]
  have a : (∃ x y, x = s ∧ y = t.2 ∧ assign J x (t.1,y)) ↔ assign J s t :=
    ⟨fun ⟨_,_,rfl,rfl,p⟩ => p,fun p => ⟨_,_,rfl,rfl,p⟩⟩
  rw [a]
  unfold assign
  rw [e]


theorem prior (l : child R s t) : s.1 < t.1 := by
  have z : Live B.H n t.1 := h.off _ _ l
  rcases covered z with ⟨i,e⟩|b
  · obtain ⟨u,x⟩ := t
    change u = _ at e
    subst u
    obtain ⟨j,m,eq,_⟩ := (h.initial_row _ _ s).mp l
    exact eq.trans_lt (base_lt B.H 0 m)
  rcases (h.children s t b).mp l with ⟨i,e,_,q,a,_⟩|⟨_,r,_⟩
  · rw [a,e]; exact base_lt B.H 0 q
  exact r

theorem late (a : valid n i) (x : Obj B) (s : Sym 0 B) :
    child R s (i,x) ↔ LateChild B.H i (value R i) x s := by
  rw [h.children _ _ a]
  exact ⟨fun t => t.elim (fun ⟨j,e,_⟩ => False.elim (later a ⟨j,e⟩)) And.right,
    fun t => .inr ⟨later a,t⟩⟩

theorem compares (s t : Sym 0 B) (w : valid n (max s.1 t.1)) : same R s t ↔ compare R s t := by
  letI := numOrder B.H
  let m := max s.1 t.1
  let J := prev R (time m (two B) (zNum B.H))
  have c (y : Sym 0 B) (l : y.1 ≤ m) (x : Sym 0 B) : child J x y ↔ child R x y := by
    apply and_iff_right
    change time y.1 (one B) (zNum B.H) < time m (two B) (zNum B.H)
    rcases l.lt_or_eq with r|r
    · exact Prod.Lex.lt_iff.mpr (.inl r)
    exact Prod.Lex.lt_iff.mpr (.inr ⟨r,Prod.Lex.lt_iff.mpr (.inl (lt_two B))⟩)
  have eq (x y : Sym 0 B) (a : child R x s) (b : child R y t) : same J x y ↔ same R x y := by
    apply and_iff_right
    exact Prod.Lex.lt_iff.mpr (.inl (max_lt ((h.prior a).trans_le (le_max_left _ _))
      ((h.prior b).trans_le (le_max_right _ _))))
  refine (h.rows (time m (two B) _) _ w).trans ?_
  change ((two B = zNum B.H ∧ _) ∨ (two B = one B ∧ _) ∨
    (two B = two B ∧ third J (eqKey s t))) ↔ _
  simp only [(zero_ne_two B).symm,(one_ne_two B).symm,true_and,false_and,false_or,
    third,eqKey_eq,and_assoc]
  have a : (∃ x y, x = s ∧ y = t ∧ compare J x y) ↔ compare J s t :=
    ⟨fun ⟨_,_,rfl,rfl,p⟩ => p,fun p => ⟨_,_,rfl,rfl,p⟩⟩
  rw [a]
  simp only [compare,c s (le_max_left _ _),c t (le_max_right _ _)]
  exact and_congr
    (forall_congr' fun x => imp_congr_right fun a => exists_congr fun y => and_congr_right (eq x y a))
    (forall_congr' fun y => imp_congr_right fun b => exists_congr fun x =>
      and_congr_right fun a => eq x y a b)

theorem mem_before (i : Ix 0 B) (d : Number B) (l : s.1 < i) (m : t.1 < i) :
    letI := numOrder B.H
    member (prev R (time i (zNum B.H) d)) s t ↔ member R s t := by
  letI := numOrder B.H
  apply exists_congr
  intro u
  have e : child (prev R (time i (zNum B.H) d)) u t ↔ child R u t :=
    and_iff_right (Prod.Lex.lt_iff.mpr (.inl m))
  rw [e]
  exact and_congr_right fun b => reads_before _ _ _ l ((h.prior b).trans m)

theorem computes (i : Ix 0 B) (ok : valid n i) : Computes B.H i (same R) (member R) (value R i) := by
  letI := numOrder B.H
  intro n d f g
  let J := prev R (time i (zNum B.H) d)
  have e : value J i = (fun m j p q => cast B.H j < cast B.H d ∧ value R i m j p q) := by
    funext m j p q
    apply propext
    refine and_congr ?_ Iff.rfl
    change time i (zNum B.H) j < time i (zNum B.H) d ↔ _
    simp only [time,Prod.Lex.lt_iff,ofLex_toLex,lt_self_iff_false,false_or,
      and_iff_right,eq_self]
    rfl
  refine (h.truth i ok n d f g).trans ?_
  change EvalBody _ _ _ _ _ _ _ _ (value J i) ↔ _
  rw [e]
  unfold EvalBody
  apply and_congr Iff.rfl
  apply and_congr_right
  intro l
  apply exists_congr
  intro p
  refine or_congr (and_congr Iff.rfl ?_) (or_congr (and_congr Iff.rfl ?_) Iff.rfl)
  · exact atoms l (fun s t a b => reads_before i d _ a b)
  exact atoms l (fun s t a b => h.mem_before i d a b)


end Solution
#print axioms Solution.computes
#print axioms Solution.compares
end
end Clips
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule

