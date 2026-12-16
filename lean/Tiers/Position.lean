import Tiers.Stack
import OneYTruth.Gap.GOneGridQuery

/-! Compress the old endpoint, its fixed finite band and the first
admissible digit into one old ordinal. High endpoints occupy one new
window per band. The input index retains all the original digits. -/
namespace OmegaY.PTO.Gap.Thin.RowRec.Stacked
open Function Reduct BoundedDef RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open GapStudy.Window
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {k r : ℕ} {c x f : U} {Γ : Set (X → U)}
noncomputable section

abbrev Request (H : HeadData V) (k r : ℕ) := Index H (k+1) r
variable {s t : Request H k r} {i j : ℕ} {v w : Axis H}

def Live (s : Request H k r) := s.digits 0 < s.target ∨ s.digits 0 = a H

theorem live_of {x : Axis H} (l : x < s.target) (p : PTO.Fits (key s) x) : Live s := by
  by_cases e : s.digits 0 = a H
  · exact .inr e
  have v : key s 0 = ↑(s.digits 0) := if_neg e
  exact .inl ((p.2 0 _ v).trans_lt l)

theorem live_small : RowRec.Small H (@Live U V H k r) := by
  intro X Γ f v
  exact (Eval.axis_lt (v.digits 0) v.target).or (Eval.axis_eq (v.digits 0) (Eval.constAxis (a H)))

def numberAt (H : HeadData V) (n : ℕ) : Num V :=
  ⟨_,(Check.in_omega H n).choose_spec.2⟩

theorem inc (H : HeadData V) {i j : ℕ} (l : i < j) :
    number H (numberAt H i) < number H (numberAt H j) :=
  HeadClock.num_mem H (Check.in_omega H i).choose_spec.1 (Check.in_omega H j).choose_spec.1 l

def tailDigits (s : Request H k r) (i : Fin k) := s.digits i.succ

def addressOf (s : Request H k r) (v : Axis H) := push H v (pack H k (tailDigits s))

theorem letter (s : Request H k r) (v : Axis H) : Letter H (k+1) (addressOf s v) :=
  word_push _ (pack_word _)

def Place (s : Request H k r) (i : ℕ) (v : Axis H) :=
  (∃ b : HeadClock.O H, s.target = b.val ∧ i = 0 ∧
      GOne.Low b (numberAt H s.band.val) (s.digits 0) v) ∨
  (s.target = a H ∧ i = s.band.val+1 ∧ v = s.digits 0)

theorem Place.bound (p : Place s i v) : i < r+1 := by
  rcases p with ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩ <;> omega

theorem exists_place (q : Live s) : ∃ i v, Place s i v := by
  rcases (le_height H s.target).eq_or_lt with e|m
  · exact ⟨_,_,.inr ⟨e,rfl,rfl⟩⟩
  obtain ⟨v,h⟩ := GOne.low_exists (b:=⟨s.target,m⟩) (numberAt H s.band.val) q
  exact ⟨0,v,.inl ⟨_,rfl,rfl,h⟩⟩

theorem Place.unique (p : Place s i v) (q : Place s j w) : i = j ∧ v = w := by
  rcases p with ⟨b,h,rfl,u⟩|⟨h,rfl,rfl⟩ <;> rcases q with ⟨d,e,rfl,t⟩|⟨e,rfl,rfl⟩
  · obtain rfl : b=d := Subtype.ext (h.symm.trans e)
    exact ⟨rfl,u.unique t⟩
  · exact (b.property.ne (h.symm.trans e)).elim
  · exact (d.property.ne (e.symm.trans h)).elim
  exact ⟨rfl,rfl⟩

def FrontLt (s t : Request H k r) :=
  s.target < t.target ∨ s.target=t.target ∧
    (s.band.val<t.band.val ∨ s.band.val=t.band.val ∧ s.digits 0<t.digits 0)

theorem Place.before (p : Place s i v) (q : Place t j w) (l : FrontLt s t) :
    i < j ∨ i=j ∧ v < w := by
  unfold FrontLt at l
  rcases p with ⟨b,h,rfl,u⟩|⟨h,rfl,rfl⟩ <;> rcases q with ⟨d,e,rfl,z⟩|⟨e,rfl,rfl⟩
  · rw [h,e,show b.val=d.val ↔ b=d from Subtype.val_inj] at l
    refine .inr ⟨rfl,u.lt z (l.imp_right fun p => ⟨p.1,?_⟩)⟩
    exact p.2.imp (inc H) (fun m => ⟨congrArg (numberAt H) m.1,m.2⟩)
  · exact .inl (Nat.succ_pos _)
  · rw [h,e] at l
    exact (d.property.not_ge (l.elim le_of_lt (fun b => b.1.le))).elim
  rw [h,e] at l
  exact (l.resolve_left (lt_irrefl _)).2.imp (fun m => Nat.succ_lt_succ m)
    (fun m => ⟨congrArg Nat.succ m.1,m.2⟩)

theorem split (l : s<t) : FrontLt s t ∨ s.target=t.target ∧ s.band=t.band ∧
    s.digits 0=t.digits 0 ∧
    GridFormula.Earlier V k (pack H k (tailDigits s)) (pack H k (tailDigits t)) := by
  rcases earlier.mp l with b|⟨b,e⟩
  · exact .inl (.inl b)
  rcases Prod.Lex.lt_iff.mp e with a|⟨a,i,e,h⟩
  · exact .inl (.inr ⟨b,.inl a⟩)
  cases i using Fin.cases with
  | zero => exact .inl (.inr ⟨b,.inr ⟨congrArg Fin.val a,GOne.digit_lt h⟩⟩)
  | succ i =>
    have v : restore (s.digits 0)=restore (t.digits 0) := e _ (Fin.succ_pos _)
    have p := congrArg (place H) v
    rw [place_restore,place_restore] at p
    exact .inr ⟨b,a,p,pack_lt ⟨i,fun j m => e j.succ (Fin.succ_lt_succ_iff.mpr m),h⟩⟩

theorem Place.lt (p : Place s i v) (q : Place t j w) (l : s<t) :
    i<j ∨ i=j ∧ GridFormula.Earlier V (k+1) (addressOf s v) (addressOf t w) := by
  rcases split l with h|⟨a,b,d,m⟩
  · exact (p.before q h).imp_right fun r => ⟨r.1,prior (.inl r.2)⟩
  have u : Place t i v := by unfold Place at *;rwa [←a,←b,←d]
  obtain ⟨rfl,rfl⟩ := u.unique q
  exact .inr ⟨rfl,prior (.inr ⟨rfl,m⟩)⟩

end
#print axioms Place.lt
#print axioms live_small
end OmegaY.PTO.Gap.Thin.RowRec.Stacked
