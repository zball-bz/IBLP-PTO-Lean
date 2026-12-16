import Carry.BareGather

/-! Exact unions by bounded separation. Only the stored representatives
are needed to capture all runs, by uniqueness. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Levels.History
variable {g N : U}

def Census (H : HeadData V) (c z : U) :=
  ∀ t, Mem V t c → ∃ p, Mem V p z ∧ PacketTower.Below V p z ∧
    ∃ k, Mem V k p ∧ ∃ d, Mem V d p ∧ LogAt H p t k d

theorem Full.census (F : Full H N z) (h : TimesSet H N c) : Census H c z := by
  intro t m
  obtain ⟨i,j,l,u⟩ := (h t).mp m
  obtain ⟨p,s,k⟩ := F.support l u
  exact ⟨p,s.1,s.2.1,k.2⟩

namespace Census
variable (F : Census H c z)
include F

theorem repr (m : Mem V t c) (r : Runs V t k d) :
    ∃ p, Mem V p z ∧ PacketTower.Below V p z ∧ Mem V k p ∧ Mem V d p ∧ LogAt H p t k d := by
  obtain ⟨p,l,e,k',u,d',v,s⟩ := F t m
  obtain ⟨rfl,rfl⟩ := Levels.History.unique H r s.2.2.2.2
  exact ⟨p,l,e,u,v,s⟩

theorem supply : Supply V z c := by
  intro t m
  obtain ⟨_,_,e,k,l,d,_,s⟩ := F t m
  exact ⟨k,d,e _ l,s.2.2.2.2⟩

theorem splice (log : Bool) :
    ∃ u, ∀ x, Mem V x u ↔ ∃ t h d, Mem V t c ∧ Runs V t h d ∧ Mem V x (if log then h else d) := by
  let A : Set (U → U) := {id}
  let B := up A (id : U → U)
  let C := up B (id : U → U)
  let D := up C (id : U → U)
  let t := Term.snd A (id : U → U)
  let p := Term.snd B (id : U → U)
  let h := Term.snd C (id : U → U)
  let d := Term.snd D (id : U → U)
  have choice : Term (up D (id : U → U))
      (fun x : (((U × U) × U) × U) × U => if log then x.1.2 else x.2) := by
    cases log
    · exact d
    exact h.fst id
  have test := exists_mem (Term.const c) (exists_mem (Term.const z)
    (exists_mem p (exists_mem (p.fst id)
      ((log_def H ((p.fst id).fst id) (((t.fst id).fst id).fst id) (h.fst id) d).and
        (Def.mem ((((ident.fst id).fst id).fst id).fst id) choice)))))
  obtain ⟨u,k⟩ := HeadClock.sliced H z test
  refine ⟨u,fun x => (k x).trans ?_⟩
  constructor
  · rintro ⟨_,t,l,p,_,h,_,d,_,a,m⟩
    exact ⟨t,h,d,l,a.2.2.2.2,m⟩
  rintro ⟨t,l,d,tc,r,e⟩
  obtain ⟨p,mp,s,ml,md,q⟩ := F.repr tc r
  have m : Mem V (if log then l else d) p := by split <;> assumption
  exact ⟨s _ (q.1.1 _ m _ e),t,tc,p,mp,l,ml,d,md,q,e⟩

theorem unionLog : ∃ g, Pool V z c g := by
  obtain ⟨g,s⟩ := F.splice true
  refine ⟨g,fun x => (s x).trans ?_⟩
  constructor
  · rintro ⟨j,h,a,l,r,u⟩
    obtain ⟨p,_,s,m,_⟩ := F.repr l r
    exact ⟨_,_,_,l,s _ m,r,u⟩
  rintro ⟨j,h,a,l,_,r,u⟩
  exact ⟨j,h,a,l,r,u⟩

theorem complete (o : Head.Ord V c) :
    ∃ g b, Strict V c g b ∧ PacketTower.Below V b z := by
  obtain ⟨g,u⟩ := F.unionLog
  obtain ⟨b,s⟩ := F.splice false
  obtain ⟨clean,total,rows⟩ := u.past H o F.supply
  refine ⟨g,b,⟨o,clean,total,rows,fun x => (s x).trans ?_⟩,?_⟩
  · constructor
    · rintro ⟨t,h,d,m,r,q⟩
      obtain ⟨_,_,k,l,_⟩ := F.repr m r
      obtain ⟨v,w,hv⟩ := r.2.2.2.2
      exact ⟨t,d,v,w,(u.same H m (k _ l) r (.inr rfl) _ _ _).mp hv,q⟩
    rintro ⟨t,d,v,w,hv,q⟩
    have m := Past.below ⟨clean,total,rows⟩ hv
    obtain ⟨h,e,l,r⟩ := F.supply t m
    have row := (u.same H m l r (.inr rfl) _ _ _).mpr hv
    obtain ⟨a,y,t'⟩ := r.2.2.2.2
    obtain rfl := (r.2.2.2.1 _ _ _ _ row).2.1 _ _ _ t' |>.1
    exact ⟨_,_,_,m,r,q⟩
  intro x m
  obtain ⟨t,h,d,l,r,e⟩ := (s x).mp m
  obtain ⟨p,_,k,_,md,q⟩ := F.repr l r
  exact k _ (q.1.1 _ md _ e)

end Census
#print axioms Census.complete
end OmegaY.PTO.Gap.Thin.Bare.Reglue
