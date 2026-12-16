import YNext.GamePairLaw

/-! Realization of the new pair in a sparse old table. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}


theorem choose_label (P : Y→Prop) [DecidablePred P] (a : Def B.H Γ P)
    (b : Seen B Γ t₁) (c : Seen B Γ t₂) :
    Seen B Γ (fun y => if P y then t₁ y else t₂ y) := by
  let f := fun y => if P y then packet (t₁ y) else packet (t₂ y)
  have t : Object B Γ f := by
    refine makeObj ?_
    intro J Δ π u v e
    have g := a.comp _ u
    have x := (send b).comp _ u
    have q := (send c).comp _ u
    refine ((g.and (equal x e)).or (g.neg.and (equal q e))).congr ?_
    intro z
    simp only [comp_apply,f]
    split <;> simp_all only [not_false_eq_true,true_and,false_and,or_false,false_or,not_true_eq_false]
  have y := recover t m
  have r : (fun y => tag B m (f y))=(fun y => if P y then t₁ y else t₂ y) := by
    funext z;unfold f;split <;> exact packet_tag _
  rw [←r];exact y

def putTwo (s : B.O) (i : B.N) (U V : Moment B (m+1)) (j : B.N) :=
  if j=i then U else if j=tip B.A (sheet s) then V else stamp m s j

theorem write_two (s : B.O) (i : B.N) (U V : Moment B (m+1)) :
    CanStamp (sheet s) (putTwo s i U V) := by
  apply canStamp_of
  intro Y Γ x l
  simp only [comp_def,putTwo]
  refine choose_label (fun z => x z=i) ?_ (Seen.fixed U) (choose_label
    (fun z => x z=tip B.A (sheet s)) ?_ (Seen.fixed V) ?_)
  all_goals inside_form

theorem reshape_pair (a : Lawful m s) (t : LastPair s i)
    (e : Promote U (stamp m s i)) (w : Margin s i U)
    (p : Adj U V) (l : U.slot=0) (z : V.slot=1) :
    ∃ d, Dropped m s d i ∧ stamp m d i=U ∧ stamp m d (tip B.A (sheet s))=V := by
  obtain ⟨d,q,u,v⟩ := (write_two s i U V).make a.stem
  have h : stamp m d i=U := (v i t.adj.left).trans (if_pos rfl)
  have j : stamp m d (tip B.A (sheet s))=V := by
    rw [v _ a.stem.top,putTwo,if_neg t.adj.lt.ne',if_pos rfl]
  have b : EarlierPair m s d i := by
    intro j l p
    rw [v _ l,putTwo,if_neg p.ne,if_neg (p.trans t.adj.lt).ne]
  have x : PairEdit m s d i := ⟨t,u,q,b,by rw [h];exact w,by rw [h,j];exact p,
    by rw [h,l],by rw [j,z]⟩
  exact ⟨d,⟨t,x.lawful a,u,b,by rw [h];exact e⟩,h,j⟩

#print axioms reshape_pair
end
end YNext.Inside.Language
