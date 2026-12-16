import YNext.TightLayers

/-! Internal bounds for all marked positions at a fixed old
owner. Finite sparse arrays may be indexed by nonstandard naturals. -/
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

open YNext.Inside.Inner (Unary Relation)
variable {p₀ q₀ r₀ : B.O}


structure Bundle (b : Stage B) (s : B.O) : Prop where
  num : ∀ i, Mem B.rel (B.number i) s
  ord : ∀ a : Stage B, a≤b → Mem B.rel (HeadClock.obj B.H a) s
  pair : ∀ u v, Mem B.rel u s → Mem B.rel v s → Mem B.rel (box u v) s
  add : ∀ u v z, Mem B.rel u s → Mem B.rel v s → Adds u v z → Mem B.rel z s

theorem bundle (b : Stage B) : ∃ s, Bundle b s := by
  obtain ⟨t,p⟩ := Parse.Descent.join_obj B.H.model.union B.H.model.pair B.ω
    (HeadClock.obj B.H (HeadClock.next B.H b))
  obtain ⟨s,y⟩ := tower_set t
  have join {u v : B.O} (a : Mem B.rel u s) (c : Mem B.rel v s) :
      ∃ i d, Layer t i d ∧ Mem B.rel u d ∧ Mem B.rel v d := by
    obtain ⟨i,f,x,k⟩ := (y _).mp a
    obtain ⟨j,g,w,l⟩ := (y _).mp c
    rcases le_total i j with q|q
    · exact ⟨j,g,w,x.monotone w q k,l⟩
    exact ⟨i,f,x,k,w.monotone x q l⟩
  refine ⟨s,?_,?_,?_,?_⟩
  · exact fun i => (y _).mpr ⟨0,t,Layer.initial t,(p _).mpr (.inl (NatPlus.mem B.H i))⟩
  · intro a l
    exact (y _).mpr ⟨0,t,Layer.initial t,(p _).mpr (.inr (l.trans_lt (HeadClock.lt_next B.H b)))⟩
  · intro u v a c
    obtain ⟨i,d,x,f,g⟩ := join a c
    obtain ⟨l,w⟩ := widen d
    exact (y _).mpr ⟨_,_,x.next w,(w _).mpr (.inr (.inl ⟨u,f,v,g,rfl⟩))⟩
  intro u v z a c q
  obtain ⟨i,d,x,f,g⟩ := join a c
  obtain ⟨l,w⟩ := widen d
  exact (y _).mpr ⟨_,_,x.next w,(w _).mpr (.inr (.inr ⟨u,f,v,g,q⟩))⟩

def Slice (g : B.O) (k : B.N) (d : B.O) :=
  ∀ z, Mem B.rel z d ↔ ∃ i, i<k ∧ Mem B.rel z g ∧ ∃ u, Graph.Pair B.rel z (B.number i) u

theorem view_Slice (p : Object B Γ u) (l : Number B Γ x) (q : Object B Γ v) :
    Def B.H Γ (fun z => Slice (u z) (x z) (v z)) := by
  unfold Slice
  inside_form

namespace Bundle
variable {b : Stage B} (q : Bundle b s)
include q
theorem slice {D : B.N→Prop} {L : B.N→B.O} (a : Writes D L g)
    (p : ∀ i,D i→Mem B.rel (L i) s) :
    ∀ k, ∃ d, Mem B.rel d s ∧ Slice g k d := by
  have t : Def B.H {Case.Val B} (fun k => ∃ d, Mem B.rel d s ∧ Slice g k d) := by
    have h := selfN B
    inside_form
  apply Case.walk _ t.forget
  · refine ⟨_,q.num 0,fun z => iff_of_false ?_ ?_⟩
    · intro e
      obtain ⟨i,l,_⟩ := Hull.older_number _ z e
      exact l.not_ge (zero_bound B.A _)
    rintro ⟨i,l,_⟩
    exact l.not_ge (zero_bound B.A _)
  rintro i ⟨d,m,h⟩
  by_cases y : D i
  · let z := box (B.number i) (L i)
    have e := q.pair _ _ (q.num i) (p i y)
    obtain ⟨f,w⟩ := HeadClock.NameCode.adjoin B.H d z
    refine ⟨f,q.add _ _ _ m e w,fun u => (w u).trans ?_⟩
    rw [h]
    constructor
    · rintro (⟨j,l,g₀⟩|rfl)
      · exact ⟨j,(lt_next B.A _ _).mpr l.le,g₀⟩
      exact ⟨i,(lt_next B.A _ _).mpr le_rfl,(a _).mpr ⟨i,y,rfl⟩,_,box_spec _ _⟩
    rintro ⟨j,l,g₀⟩
    rcases ((lt_next B.A _ _).mp l).lt_or_eq with k|rfl
    · exact .inl ⟨_,k,g₀⟩
    exact .inr (a.row_eq g₀).2
  refine ⟨d,m,fun u => (h u).trans ?_⟩
  constructor
  · rintro ⟨j,l,g₀⟩;exact ⟨j,(lt_next B.A _ _).mpr l.le,g₀⟩
  rintro ⟨j,l,g₀⟩
  rcases ((lt_next B.A _ _).mp l).lt_or_eq with k|rfl
  · exact ⟨_,k,g₀⟩
  exact (y (a.row_eq g₀).1).elim

theorem array {D : B.N→Prop} {L : B.N→B.O} (a : Writes D L g)
    (p : ∀ i,D i→Mem B.rel (L i) s) (e : ∀ i,D i→i<k) : Mem B.rel g s := by
  obtain ⟨d,l,f⟩ := q.slice a p k
  suffices d=g by rwa [←this]
  apply Image.ext B.H.model
  intro u
  rw [f]
  constructor
  · exact fun ⟨_,_,b,_⟩ => b
  intro h
  obtain ⟨i,t,rfl⟩ := (a _).mp h
  exact ⟨i,e _ t,h,_,box_spec _ _⟩

theorem code {a : Ord B} (h : a≤b.val) : Mem B.rel (ordCode B a) s := by
  rw [code_ord_small (h.trans_lt b.property)]
  exact q.pair _ _ (q.num _) (q.ord _ h)

theorem label (e : U.owner≤b.val) : Mem B.rel (packet U) s :=
  q.pair _ _ (q.pair _ _ (q.code e) (q.num _)) (q.pair _ _ (q.code (U.below.trans e)) (q.num _))

theorem saved (v : Fits U d) (e : U.owner≤b.val) : Mem B.rel d s := by
  have a := v.1.framed
  have h := q.array (k:=B.A.raw.S (tip B.A (sheet d))) a.2
    (fun _ t => q.label ((Moment.owner_le (v.2.1 _ t).le).trans e))
    (fun _ t => (lt_next B.A _ _).mpr (v.1.stem.max _ t))
  exact a.1.symm ▸ q.pair _ _ (q.num (sheet d)) h

end Bundle

#print axioms bundle
#print axioms Bundle.saved
end
end YNext.Inside.Language
