import Carry.BareGround

/-! A proper cut in the model-theoretic sense. Every open model has an
initial substructure still satisfying all its axioms, in which the
single bounded collection instance fails. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


variable {n : ℕ}
namespace Chain
variable (S : Chain V n)

def idx : S.Obj := ⟨S.R,S.down S.cap _ (num_old S.head S.num)⟩
theorem index : Check.NatAt S.rel (n+1) S.idx :=
  (S.passage.numeral _ _).mpr S.num

theorem ask_absolute (q p : S.Obj) :
    Ask S.core S.idx q p ↔ Ask S.head S.R q.val p.val := by
  let σ (i : ℕ) := if i=0 then q else if i=1 then p else if i=2 then S.cap else
    if i=3 then S.headSet else S.idx
  let τ := S.baseMap ∘ σ
  have a := Syntax.correct (D:=fun _ => True) (ζ:=fun _ _ => False) (σ:=σ) S.core rfl rfl
  have b := Syntax.correct (D:=fun _ => True) (ζ:=fun _ _ => False) (σ:=τ) S.head rfl rfl
  have abs : Syntax.ask.Real S.rel (fun _ => True) σ (fun _ _ => False) ↔
      Syntax.ask.Real V (fun _ => True) τ (fun _ _ => False) :=
    Syntax.ask_small.absolute S.baseMap S.passage.mem S.passage.down (fun _ => rfl)
  exact a.symm.trans (abs.trans b)

theorem has_each : Each S.core S.idx := by
  have l := (each_iff S.M S.num).mp S.each
  intro x m
  obtain ⟨_,c,h,D,_,b,s,R,t,e,u⟩ := store_one S.head S.M.vl l (q:=x.val) m
  obtain rfl := Check.unique S.head _ e S.num
  obtain ⟨i,q,g,_,v⟩ := clock_end S.head h
  obtain rfl := Check.unique S.head _ g S.num
  have level : S.Level D.last := ⟨q,c,v,D,rfl⟩
  have k := D.contains (.inr rfl) s.cap (.inl s.ht)
  rw [←D.end_eq] at k
  let p : S.Obj := ⟨D.L b,⟨_,level,k⟩⟩
  exact ⟨p,(S.ask_absolute x p).mpr ⟨t,u.1.2.2.2.1,u⟩⟩

theorem misses (z : S.Obj) :
    ∃ q, Mem S.rel q S.cap ∧ ∀ p, Mem S.rel p z → ¬Ask S.core S.idx q p := by
  obtain ⟨d,⟨x,c,a⟩,l⟩ := z.property
  let q : S.Obj := ⟨x,S.down S.cap x a.1.right⟩
  refine ⟨q,a.1.right,?_⟩
  intro p m b
  obtain ⟨t,mt,s⟩ := (S.ask_absolute q p).mp b
  have u := s.read (num_old S.head S.num) a.1.right
  obtain rfl := a.1.unique u
  have cd := Stage.trans a _ (Stage.trans a _ l _ m) _ mt
  exact irreflexive S.head _ ((Stage.trace a _).mpr ⟨cd,Stage.ord a⟩)

theorem failure : ¬CollectAt S.core S.idx := by
  intro h
  obtain ⟨z,g⟩ := h S.has_each
  obtain ⟨q,k,l⟩ := S.misses z
  obtain ⟨p,m,r⟩ := g q k
  exact l p m r

theorem proper :
    NoBound S.core (n+2) ∧ ¬Global S.core (n+2) := by
  have h := one_instance S.ground S.index
  exact ⟨h.2.1.mpr S.has_each,fun g => S.failure (h.2.2.mp g).2⟩

theorem counter :
    (∀ p ∈ loose n, Valid S.rel (fun _ => True) p) ∧
      ¬Valid S.rel (fun _ => True) (Syntax.atBlock n Syntax.collectAx) := by
  letI : Nonempty S.Obj := ⟨S.om⟩
  have model := (loose_models (V:=S.rel) n).mpr ⟨S.ground,S.proper.1⟩
  exact ⟨model,fun m => S.proper.2 ((Syntax.add_valid S.ground n).mp
    ⟨model _ (.inr rfl),m⟩)⟩

end Chain

#print axioms Chain.counter
#print axioms Chain.proper
end OmegaY.PTO.Gap.Thin.Bare.Reglue
