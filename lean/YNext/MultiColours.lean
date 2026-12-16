import YNext.MultiPlates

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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}


def Origin (U : Moment B (m+1)) := U.band=0 ∧ U.digit=high B ∧ U.slot=0

def Tone (U : Moment B (m+1)) (i : B.N) :=
  (U.slot=0 ∧ i=0) ∨ (U.slot=1 ∧ i=1)

def Adj (U V : Moment B (m+1)) :=
  U.owner=V.owner ∧ ((V.slot=0 ∧ U.fee<V.fee) ∨
    (V.slot=1 ∧ U.slot=0 ∧ U.fee=V.fee))

def Ahead (V W : Moment B (m+1)) :=
  ∀ x : Moment B (m+1), Allows V.owner x.digit → x.fee<V.fee → x.fee<W.fee

def Bound (U V W : Moment B (m+1)) :=
  U.owner<W.owner ∨ U.owner=W.owner ∧ Ahead V W

theorem view_Origin (a : Seen B Γ t₁) : Def B.H Γ (fun z => Origin (t₁ z)) := by
  unfold Origin
  vector_form

theorem view_Tone (a : Seen B Γ t₁) (p : Number B Γ x) :
    Def B.H Γ (fun z => Tone (t₁ z) (x z)) := by
  unfold Tone
  vector_form

theorem view_Adj (a : Seen B Γ t₁) (b : Seen B Γ t₂) :
    Def B.H Γ (fun z => Adj (t₁ z) (t₂ z)) := by
  unfold Adj
  vector_form


theorem view_Ahead (b : Seen B Γ t₂) (c : Seen B Γ t₃) :
    Def B.H Γ (fun z => Ahead (t₂ z) (t₃ z)) := by
  unfold Ahead
  refine allMoment ?_
  intro J Θ π h t k
  exact (view_Allows (h.point b.owner) k.digit).imp
    ((ltPrice (view_fee k) (view_fee (b.comp h))).imp
      (ltPrice (view_fee k) (view_fee (c.comp h))))

theorem view_Bound (a : Seen B Γ t₁) (b : Seen B Γ t₂) (c : Seen B Γ t₃) :
    Def B.H Γ (fun z => Bound (t₁ z) (t₂ z) (t₃ z)) := by
  unfold Bound
  vector_form

theorem Tone.zero (h : Tone U i) : U.slot=0 ↔ i=0 := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩ <;> simp [t]

theorem Tone.one (h : Tone U i) : U.slot=1 ↔ i=1 := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩ <;> simp [t]

theorem Tone.ne (h : Tone U i) (l : i≠0) : U.slot=1 :=
  (h.resolve_left (fun e => l e.2)).1

theorem Tone.choose (h : Tone U i) : U.slot=0 ∨ U.slot=1 := h.imp And.left And.left

theorem Tone.physical (a : Tone U i) (b : Tone V j) (e : U.slot=V.slot) : i=j := by
  rcases a.choose with p|p
  · exact (a.zero.mp p).trans (b.zero.mp (e.symm.trans p)).symm
  exact (a.one.mp p).trans (b.one.mp (e.symm.trans p)).symm

theorem Tone.symbolic (a : Tone U i) (b : Tone V j) (e : i=j) : U.slot=V.slot := by
  rcases a with ⟨p,t⟩|⟨p,t⟩
  · exact p.trans (b.zero.mpr (e.symm.trans t)).symm
  exact p.trans (b.one.mpr (e.symm.trans t)).symm


omit [Dimension B] in
theorem NextBand.lt {i j : Fin (m+1)} (h : NextBand i j) : i<j :=
  Fin.lt_def.mpr (h ▸ Nat.lt_succ_self _)



theorem Adj.incr (a : Adj U V) : U<V := by
  rcases a with ⟨e,⟨_,t⟩|⟨p,q,t⟩⟩
  · exact Moment.cheap e t
  exact (Moment.lt_fee _ _).mpr (.inr ⟨e,.inr ⟨t,by rw [p,q];decide⟩⟩)

theorem Adj.beforeOne (a : Adj U V) (p : V.slot=1) :
    U.slot=0 ∧ U.band=V.band ∧ U.digit=V.digit := by
  rcases a.2 with ⟨h,_⟩|⟨_,u,v⟩
  · have := p.symm.trans h;contradiction
  exact ⟨u,Moment.same_fee.mp v⟩

theorem Adj.beforeZero (a : Adj U V) (p : V.slot=0) : U.fee<V.fee := by
  exact (a.2.resolve_right (fun h => by have := p.symm.trans h.1; contradiction)).2

theorem Ahead.of_le (q : V.fee≤W.fee) : Ahead V W := fun _ _ l => l.trans_le q
theorem Ahead.refl (V : Moment B (m+1)) : Ahead V V := .of_le le_rfl

theorem Ahead.trans (a : Ahead U V) (b : Ahead V W) (l : U.owner≤V.owner) : Ahead U W :=
  fun x h t => b x (h.mono l) (a x h t)

theorem Ahead.mono (a : Ahead U V) (b : V.fee≤W.fee) : Ahead U W :=
  fun x h t => (a x h t).trans_le b

theorem Bound.descend (a : Bound U V W) (l : L.owner≤V.owner) (e : Ahead L V) :
    Bound U L W := a.imp_right fun h => ⟨h.1,e.trans h.2 l⟩

theorem Bound.increase (a : Bound U V W) (e : W≤L) : Bound U V L := by
  rcases (Moment.owner_le e).lt_or_eq with h|h
  · exact .inl ((le_of_lt_or_eq (a.imp_right And.left)).trans_lt h)
  exact a.imp (fun q => q.trans_eq h) fun q => ⟨q.1.trans h,q.2.mono (Moment.fee_le e h)⟩

theorem Bound.here (a : Bound U V W) (h : U.owner=W.owner) : Ahead V W :=
  (a.resolve_left h.not_lt).2

#print axioms view_Ahead
#print axioms Adj.incr
end
end YNext.Inside.Language.Multi
