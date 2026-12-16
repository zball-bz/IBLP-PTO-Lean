import IBLPShift.Repeat
import OneYTruth.PairPTO.Epsilon
import Mathlib.SetTheory.Ordinal.Rank

/-! Rank of the actual child relation. For a standard diagram at or
below 030 it is the order type of the strict standard initial segment. -/
namespace IBLP.Shift
open WF030 Ordinal OneY.PairPTO
open scoped Ordinal
noncomputable section
variable {X Y T : Diagram} {a : Ordinal.{0}}

open Classical in
def R (X : Diagram) : Ordinal.{0} :=
  if h : Sound X then h.acc.rank else 0

theorem rank_of (h : Sound X) : R X=h.acc.rank := dif_pos h

theorem step_lt (h : Sound X) (e : Child Y X) : R Y<R X := by
  rw [rank_of h,rank_of (h.ofPath (h.pathOfChild e))]
  exact h.acc.rank_lt_of_rel e

theorem des_lt (h : Sound X) (e : Descent Y X) : R Y<R X := by
  induction e with
  | single t => exact step_lt h t
  | tail _ t ih => exact (ih (h.ofPath (h.pathOfChild t))).trans (step_lt h t)

theorem lt_step (h : Sound X) (l : a<R X) : ∃ n, a≤R (op X n) ∧ X ≠ [] := by
  rw [rank_of h,Acc.rank_eq,Ordinal.lt_iSup_iff] at l
  obtain ⟨⟨y,ne,n,rfl⟩,w⟩ := l
  exact ⟨n,by rw [rank_of (h.next n)];exact Order.lt_succ_iff.mp w,ne⟩

@[simp] theorem rank_empty : R []=0 := by
  apply le_antisymm _ bot_le
  apply le_of_forall_lt
  intro a l
  obtain ⟨_,_,ne⟩ := lt_step Sound.nil l
  contradiction

theorem rank_pos (h : Sound X) (n : X≠[]) : 0<R X :=
  bot_le.trans_lt (step_lt h ⟨n,0,rfl⟩)

theorem succ_eq (h : Sound X) (ne : X≠[]) (z : (active X).pivot=0) :
    R X=Order.succ (R X.dropLast) := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro a l
    obtain ⟨n,b,_⟩ := lt_step h l
    rw [op,if_pos (.inr z)] at b
    exact Order.lt_succ_iff.mpr b
  exact Order.succ_le_iff.mpr (step_lt h ⟨ne,0,rfl⟩)

theorem proper_lt (s : Sound X) (p : Y <+: X) (ne : Y≠X) : R Y<R X :=
  des_lt s ((s.order (Path.ofPrefix p) (.here _)).mpr (strictPrefix p ne))

theorem expand_lim (s : Sound X) (p : 0<(active X).pivot) :
    R X=⨆ n : ℕ, R (op X (n+2)) := by
  have h := bare_of s p
  apply le_antisymm
  · apply le_of_forall_lt
    intro a l
    obtain ⟨i,lo,_⟩ := lt_step s l
    let n := (op X i).length+i+1
    have t : (op X i).length<(op X (n+2)).length := by
      rw [expand_op p]
      have b := scanSize X.dropLast (List.replicate (X.length-1) [])
        ((copies X (n+1)).dropLast.drop (X.length-1))
      have g := h.ready.longer h.ctrl (n+1)
      apply lt_of_lt_of_le _ b
      rw [List.length_dropLast,List.length_drop,List.length_dropLast]
      unfold n at *
      omega
    exact Ordinal.lt_iSup_iff.mpr ⟨n,lo.trans_lt (proper_lt (s.next _)
      (s.nested (by unfold n;omega)) (fun e => t.ne (congrArg List.length e)))⟩
  exact Ordinal.iSup_le_iff.mpr fun n => (step_lt s ⟨List.ne_nil_of_length_pos h.ne,n+2,rfl⟩).le

def Beneath (T : Diagram) := {X : Diagram // Standard X ∧ keys X<keys T}
def priorTo (T : Diagram) (x y : Beneath T) := keys x.val<keys y.val

theorem below_path (p : Path IBLP.D T) (x : Beneath T) : Path IBLP.D x.val :=
  (initial030 _).mp ⟨x.property.1,List.le_trans (List.le_of_lt x.property.2) (path_le p)⟩

theorem order_below (p : Path IBLP.D T) : IsWellOrder (Beneath T) (priorTo T) where
  wf := by
    let f : Beneath T → Domain IBLP.D := fun x => ⟨x.val,below_path p x⟩
    exact InvImage.wf f wellOrder030.wf
  trichotomous x y l m := by
    rcases wellOrder030.tri ⟨x.val,below_path p x⟩ ⟨y.val,below_path p y⟩ with a|a|a
    · exact (l a).elim
    · exact Subtype.ext (congrArg (fun u : Domain IBLP.D => u.val) a)
    exact (m a).elim

theorem realizes {X : Diagram} (p : Path IBLP.D X) (l : a≤R X) :
    ∃ Y, Path X Y ∧ R Y=a := by
  suffices g : ∀ Z, Sound Z → a≤R Z → ∃ Y, Path Z Y ∧ R Y=a from
    g X (sound030.ofPath p) l
  intro Z s
  induction s with
  | @check Z rows idx ok next ih =>
    intro e
    rcases e.eq_or_lt with d|d
    · exact ⟨Z,.here _,d.symm⟩
    obtain ⟨n,h,ne⟩ := lt_step (.check rows idx ok next) d
    obtain ⟨W,w,e⟩ := ih ne n h
    exact ⟨_,(Path.single _ _ (ok _)).trans w,e⟩

theorem strict_path (p : Path IBLP.D X) (l : a<R X) :
    ∃ Y, Path IBLP.D Y ∧ keys Y<keys X ∧ R Y=a := by
  have h := sound030.ofPath p
  obtain ⟨n,w,ne⟩ := lt_step h l
  obtain ⟨Y,q,t⟩ := realizes (p.next n (h.always _)) w
  refine ⟨Y,p.trans ((Path.single _ n (h.always _)).trans q),?_,t⟩
  have z := h.smaller ne n
  rcases (h.next n).tri q (.here _) with e|rfl|e
  · exact List.lt_trans (((h.next n).order q (.here _)).mp e) z
  · exact z
  have f := (h.next n).ofPath q
  exact ((des_lt f e).not_ge (t.symm ▸ w)).elim

theorem strict_rank (p : Path IBLP.D T) :
    @type _ (priorTo T) (order_below p) = R T := by
  letI := order_below p
  have eq (x : Beneath T) : typein (priorTo T) x=R x.val := by
    induction x using (order_below p).wf.induction with
    | h x ih =>
      have px := below_path p x
      apply le_antisymm
      · apply le_of_forall_lt
        intro a l
        obtain ⟨y,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
        have ly := (typein_lt_typein _).mp l
        rw [ih y ly]
        exact des_lt (sound030.ofPath px) ((sound030.order (below_path p y) px).mpr ly)
      apply le_of_forall_lt
      intro a l
      obtain ⟨Y,q,e,rfl⟩ := strict_path px l
      let y : Beneath T := ⟨Y,(fromD q).1,List.lt_trans e x.property.2⟩
      have ly : priorTo T y x := e
      exact (ih y ly).symm.trans_lt ((typein_lt_typein _).mpr ly)
  apply le_antisymm
  · apply le_of_forall_lt
    intro a l
    obtain ⟨x,rfl⟩ := typein_surj _ l
    rw [eq]
    exact des_lt (sound030.ofPath p) ((sound030.order (below_path p x) p).mpr x.property.2)
  apply le_of_forall_lt
  intro a l
  obtain ⟨Y,q,e,rfl⟩ := strict_path p l
  let y : Beneath T := ⟨Y,(fromD q).1,e⟩
  exact (eq y).symm.trans_lt (typein_lt_type _ _)

end
#print axioms strict_rank
#print axioms expand_lim
end IBLP.Shift
