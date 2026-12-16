import YNext.MultiInvariant
import PanelCut.Back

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
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

def Promote (U V : Moment B (m+1)) :=
  U.owner=V.owner ∧ U.band=V.band ∧ U.digit<V.digit ∧ Allows V.owner V.digit

def EndCase (s d i : B.N) (U V : Moment B (m+1)) :=
  ((start B.A d i ↔ start B.A s i) ∧ slot B.A d i=slot B.A s i ∧ V=U) ∨
  (¬hot B.A d i ∧ slot B.A d i=0 ∧ V.slot=0 ∧
    ((start B.A d i ∧ U.owner<V.owner ∧ Origin V) ∨
      (¬start B.A d i ∧ ¬start B.A s i ∧ 0< i ∧ Promote U V)))

structure Cut (m : ℕ) (s d : B.O) : Prop where
  prune : Prune B.A (sheet s) (sheet d)
  normal : Normalize B.A (sheet d)
  framed : Framed m d
  keep : ∀ i, listed d i → i<tip B.A (sheet d) → stamp m d i=stamp m s i
  last : EndCase (sheet s) (sheet d) (tip B.A (sheet d))
    (stamp m s (tip B.A (sheet d))) (stamp m d (tip B.A (sheet d)))

omit [Dimension B] in
theorem arith_Prune (h : Number B Γ x) (p : Number B Γ y) :
    Def B.H Γ (fun z => Prune B.A (x z) (y z)) :=
  predicate2 (F:=Prune) @Prune_def h p

theorem view_EndCase (h : Number B Γ x) (t : Number B Γ y) (b : Number B Γ z)
    (p : Seen B Γ t₁) (q : Seen B Γ t₂) :
    Def B.H Γ (fun a => EndCase (x a) (y a) (z a) (t₁ a) (t₂ a)) := by
  unfold EndCase Promote
  vector_form

theorem view_Cut (h : Object B Γ u) (p : Object B Γ v) (m : ℕ) :
    Def B.H Γ (fun z => Cut m (u z) (v z)) := by
  have t : Def B.H Γ (fun z => Prune B.A (sheet (u z)) (sheet (v z)) ∧
      Normalize B.A (sheet (v z)) ∧ Framed m (v z) ∧
      (∀ i, listed (v z) i → i<tip B.A (sheet (v z)) → stamp m (v z) i=stamp m (u z) i) ∧
      EndCase (sheet (u z)) (sheet (v z)) (tip B.A (sheet (v z)))
        (stamp m (u z) (tip B.A (sheet (v z)))) (stamp m (v z) (tip B.A (sheet (v z))))) := by
    vector_form
  exact t.congr fun _ => ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,
    fun f => ⟨f.prune,f.normal,f.framed,f.keep,f.last⟩⟩


theorem Promote.fee (t : Promote V W) : V.fee<W.fee :=
  Moment.fee_lt.mpr (.inr ⟨t.2.1,t.2.2.1⟩)

theorem Adj.promote (h : Adj U V) (t : Promote V W) (e : W.slot=0) : Adj U W :=
  ⟨h.1.trans t.1,.inl ⟨e,(Moment.fee_le h.incr.le h.1).trans_lt t.fee⟩⟩

theorem EndCase.mono (a : EndCase i j k U V) : U≤V := by
  rcases a with ⟨_,_,rfl⟩|⟨_,_,_,⟨_,p,_⟩|⟨_,_,_,u⟩⟩
  · exact le_rfl
  · exact (Moment.early_owner p).le
  exact (Moment.cheap u.1 u.fee).le

theorem EndCase.active (a : EndCase i j k U V) (h : hot B.A j k) : V=U :=
  (a.resolve_right (fun p => p.1 h)).2.2

theorem EndCase.image {i' j' k' : B.N} (a : EndCase i j k U V)
    (b : Icon B.A i i' k k') (c : Icon B.A j j' k k') (p : 0<k')
    (z : ¬hot B.A j' k') : EndCase i' j' k' U V := by
  rcases a with ⟨e,d,rfl⟩|⟨_,d,w,h⟩
  · exact .inl ⟨c.start.trans (e.trans b.start.symm),c.slot.trans (d.trans b.slot.symm),rfl⟩
  refine .inr ⟨z,c.slot.trans d,w,?_⟩
  exact h.imp (fun q => ⟨c.start.mpr q.1,q.2⟩)
    (fun q => ⟨mt c.start.mp q.1,mt b.start.mp q.2.1,p,q.2.2.2⟩)

#print axioms view_Cut
end
end YNext.Inside.Language.Multi
