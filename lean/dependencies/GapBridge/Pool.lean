import GapBridge.Iteration
import GapBridge.Read

/-!
# A pool closed under any one bounded update of a real

First put its finite parameter set in a packet. A later limit pool in
that same packet contains the new definition for every member, with
arbitrary number parameters. There is no appeal to external induction
on the ordinal of a model.
-/
namespace OmegaY.PTO.Gap.Thin.Tower
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct BoundedDef Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open _root_.OmegaY.PTO.Gap.Tower
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {A : Raw (Tests V)} {k : ℕ}

def SmallOp (H : HeadData V) (F : U → Num V → Num V → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {u : X → U} {l v : X → Num V},
    Term Γ u → Calc H Γ l → Calc H Γ v → Def V Γ (fun x => F (u x) (l x) (v x))

def Closed (H : HeadData V) (F : U → Num V → Num V → Prop) (Z : U) :=
  Mem V H.omega Z ∧ ∀ u, Mem V u Z → ∀ l : Num V, ∃ g, Mem V g Z ∧
    ∀ x : Num V, read V g x ↔ F u l x

def ctx (V : ℕ → U → U → Prop) : Set ((U × Num V) × U → U) :=
  {Prod.snd,fun t => t.1.1,fun t => t.1.2.val}

theorem pool (M : Model true k V) {F : U → Num V → Num V → Prop} (p : SmallOp M.toHeadData F) :
    ∃ Z, Closed M.toHeadData F Z := by
  let H := M.toHeadData
  let A : Set ((U × Num V) × U → U) := ctx V
  have form : Def V A (fun t => ∃ x : Num V, x.val=t.2 ∧ F t.1.1 t.1.2 x) := by
    have a : Term A Prod.snd := .inl (by simp [A,ctx])
    have b : Term A (fun t => t.1.1) := .inl (by simp [A,ctx])
    have c : Term A (fun t => t.1.2.val) := .inl (by simp [A,ctx])
    refine Def.existsNum H ?_
    intro Y Δ π w x l
    exact (Def.eq l (w.term a)).and
      (p (w.term b) (Eval.number H (a:=fun z => (π z).1.2) (w.term c)) (Eval.number H l))
  obtain ⟨B,build⟩ := placement H form
  obtain ⟨N,D,i,mi,inside,last⟩ := PacketTower.tail M B
  obtain ⟨w,hw⟩ := PacketTower.word_exists H (k+1)
  obtain ⟨x,j,mj,gx,ex⟩ := D.rank N.val (.inr rfl) hw
  have ij := D.inc _ _ (last _ _ _ hw gx ex) mj
  have jc := (D.stage _ mj).2
  have wj : Mem V H.omega (D.L (D.start j)) :=
    D.trans _ (.inl jc) _ (D.contains mj) _ ((H.old _).mp H.shared)
  have wi : Mem V H.omega (D.L (D.start i)) :=
    D.trans _ (.inl (D.stage _ mi).2) _ (D.contains mi) _ ((H.old _).mp H.shared)
  refine ⟨_,wj,?_⟩
  intro u mu l
  obtain ⟨z,mz,uz⟩ := ParameterRows.open_row D mj mu
  have sub (z) (m : Mem V z (D.start j)) := D.run.1.1 _ jc _ m
  have both : ∃ t, Mem V t (D.start j) ∧ Mem V u (D.L t) ∧ Mem V H.omega (D.L t) ∧
      ∀ q ∈ B, Mem V q (D.L t) := by
    by_cases a : Mem V (D.start i) z
    · have v := D.nested _ _ a (.inl (sub _ mz))
      exact ⟨z,mz,uz,v _ wi,fun q h => v _ (inside q h)⟩
    by_cases b : Mem V z (D.start i)
    · exact ⟨_,ij,D.nested _ _ b (.inl (D.stage _ mi).2) _ uz,wi,inside⟩
    have eq := HeadClock.compareIn H (PairLex.member_ord D.run.1 jc) ij mz a b
    subst z
    exact ⟨_,ij,uz,wi,inside⟩
  obtain ⟨t,mt,ut,wt,params⟩ := both
  obtain ⟨b,mb,before⟩ := D.successor mj mt
  obtain ⟨d,e,_,truth⟩ := D.truth (.inl (sub _ mt))
  have tr := D.trans _ (.inl (sub _ mt))
  have wh (x : Num V) : Mem V x.val (D.L t) :=
    tr _ wt _ ((H.numbers _).mp x.property)
  have usable : Available V A (u,l) (D.L t) := by
    rintro _ (rfl|rfl|rfl)
    · exact .inl fun _ => rfl
    · exact .inr ⟨_,ut,fun _ => rfl⟩
    exact .inr ⟨_,wh l,fun _ => rfl⟩
  obtain ⟨y,my,v⟩ := build (u,l) (D.L t) (D.L b) d e tr params usable truth
    (D.defn (.inl (sub _ mb)) before truth)
  refine ⟨y,D.nested _ _ mb (.inl jc) _ my,fun x => ?_⟩
  change Mem V x.val y ↔ _
  rw [v]
  exact ⟨fun ⟨_,r,a,g⟩ => Subtype.ext a ▸ g,fun h => ⟨wh x,x,rfl,h⟩⟩

#print axioms pool
end OmegaY.PTO.Gap.Thin.Tower
