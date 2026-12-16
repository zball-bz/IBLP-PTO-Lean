import GapNext.DynamicJourney

/-! A genuine well-order bounded by a fixed strict-root transcript. Each finite
source point has a permanent name. Their appointed final name bounds the entire union.
The argument follows OneYTruth/BareGap/FairBound and its upstream dependencies in
Phyrion1343/WO-PTO-Lean b4dc246 (Apache-2.0, see ../LICENSE-WO-PTO-Lean),
with the strict initial charge convention used throughout this development. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}


open Price (old old_of_lt old_of_ge old_cut)
variable {x : Point r} {D : Scores}

theorem last_pos (a : 0 < r) :
    ∀ t, (stage r t).pos (r-1)+1=(stage r t).width := by
  intro t
  induction t with
  | zero => exact Nat.sub_add_cancel a
  | succ t ih =>
    let S := stage r t
    let v := schedule t
    have e : r-1 < S.width :=
      (show r-1 < (stage r 0).width from by change r-1 < r; omega).trans_le (width_mono (Nat.zero_le t))
    rw [stage_succ,Stage.next]
    split
    · next m =>
      have k : S.pos v.c < S.pos v.u := m.2.2.1.2.2
      have u := S.slot (show v.u < S.width from m.2.2.1.2.1)
      rw [S.pos_old v m e,old_of_ge (show S.pos v.c ≤ S.pos (r-1) from
        Nat.le_of_lt_succ ((k.trans u).trans_eq ih.symm))]
      change (stage r t).pos (r-1)+(S.pos v.u-S.pos v.c)+1 =
        (stage r t).width+(S.pos v.u-S.pos v.c)
      omega
    exact ih

def lastPt (a : 0 < r) : Point r := original (r-1) (by omega)

theorem top (a : 0 < r) (x : Point r) : x=lastPt a ∨ lt x (lastPt a) := by
  obtain ⟨t,h⟩ := x.born
  have g : (lastPt a).Alive t := Point.Alive.mono (show (lastPt a).Alive 0 from by
    change r-1 < r;omega) (Nat.zero_le t)
  have m : (stage r t).pos x.name < (stage r t).pos (lastPt a).name+1 :=
    ((stage r t).slot h).trans_eq (last_pos a t).symm
  rcases (Nat.le_of_lt_succ m).eq_or_lt with e|e
  · exact .inl (Point.ext ((stage r t).unique h g e))
  exact .inr ⟨t,h,g,e⟩

def marked (x : Point r) (Y : ℕ × Scores) := ∃ i, Y.1=(stage r i).width+2 ∧ Flag x i Y.2

theorem smaller {x y : Point r} {Y : ℕ × Scores} (m : marked x Y) (l : lt y x) :
    ∃ Z, step 1 Z Y ∧ marked y Z := by
  obtain ⟨w,D⟩ := Y
  obtain ⟨i,e,f⟩ := m
  obtain ⟨j,E,a,b⟩ := f.descend l
  exact ⟨_,show step 1 ((stage r j).width+2,E) (w,D) from (show w=_ from e).symm ▸ a,j,rfl,b⟩

theorem accessible {Y : ℕ × Scores} (a : Acc (step 1) Y) (m : marked x Y) : Acc lt x := by
  induction a generalizing x with
  | intro x _ ih =>
    constructor
    intro y l
    obtain ⟨_,e,g⟩ := smaller m l
    exact ih _ e g

theorem order (a : 0 < r) : IsWellOrder (Point r) lt where
  trichotomous := fun x y u v => ((lt_total x y).resolve_left u).resolve_right v
  wf := by
    have h := accessible (SpineOrder.acc (r+2))
      (show marked (lastPt a) _ from ⟨0,rfl,now _ (by change r-1 < r;omega)⟩)
    exact ⟨fun x => (top a x).elim (fun e => e.symm ▸ h) (fun e => h.inv e)⟩

theorem marked_bound [IsWellOrder (Point r) lt] {Y : ℕ × Scores}
    (a : Acc (step 1) Y) (m : marked x Y) : typein lt x ≤ a.rank := by
  induction a generalizing x with
  | intro Y h ih =>
    apply le_of_forall_lt
    intro z p
    obtain ⟨y,rfl⟩ := typein_surj (@lt r) (p.trans (typein_lt_type _ _))
    obtain ⟨Z,d,e⟩ := smaller m ((typein_lt_typein lt).mp p)
    exact (ih _ d e).trans_lt (Acc.rank_lt_of_rel (Acc.intro _ h) d)

theorem original_bound (a : 0 < r) (i : ℕ) (l : i < r) :
    letI := order a
    typein (@lt r) (original i l) ≤ SpineOrder.rank (r+2) := by
  letI := order a
  exact marked_bound (SpineOrder.acc _) ⟨0,rfl,now _ l⟩

#print axioms order
#print axioms original_bound
end GapStudy.GapNext.Dynamic

