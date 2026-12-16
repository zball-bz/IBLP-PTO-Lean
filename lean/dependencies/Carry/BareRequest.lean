import Carry.BareCofinal

/-! The witnesses needed over the open cut can be checked by a
bounded predicate. First recover the head at its proper place. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Levels.History
variable {n : ℕ} {g : U}

theorem head_at (M : Ground V) (h : Runs V c g d) (l : Levels.Through V c M.height) :
    ∃ v t, Levels.Row V g M.height M.carrier v t := by
  let H := M.toHeadData
  obtain ⟨_,k,_,_,s⟩ := (Global.one_iff H).mp (first M)
  obtain ⟨a,v,t,f⟩ := h.2.2.1 _ l
  have lim : Endpoint.Limit V H.height := height_open H
  have law := (h.2.2.2.1 _ _ _ _ f).2.2.2.2.1
    ⟨fun e => e _ (omega_below H),lim.no H H.height_ord⟩
  have align {i : U} (m : Mem V i H.height) : Same V g k i := by
    obtain ⟨u,b,w,z,_⟩ := s.cut H m
    exact fun x p r => (coherent H h z (.inl (l.down h.1 m)) (.inr rfl) _ _ _).trans
      (w.same (.inr rfl) x p r).symm
  have eq : a=H.carrier := by
    apply Check.ext H
    intro x
    rw [law x,s.2.2.2.2 x]
    constructor
    · rintro ⟨i,m,y,b,r,z,q⟩
      exact ⟨_,_,_,_,(align m y b r).mp z,q⟩
    rintro ⟨i,y,b,r,z,q⟩
    have m := s.pre z
    exact ⟨i,m,y,b,r,(align m y b r).mpr z,q⟩
  exact ⟨v,t,eq ▸ f⟩

def Ask (H : HeadData V) (R q p : U) :=
  ∃ t, Mem V t p ∧ Keeps H p R q t

def Each (H : HeadData V) (R : U) :=
  ∀ q, Mem V q H.height → ∃ p, Ask H R q p

def Bound (H : HeadData V) (R z : U) :=
  ∀ q, Mem V q H.height → ∃ p, Mem V p z ∧ Ask H R q p

theorem ask_def (H : HeadData V) (R : U) : HeadClock.Small₂ V (Ask H R) := by
  intro X Γ u v x y
  exact exists_mem y (keeps_def H (y.fst id) (Term.const R) (x.fst id) (Term.snd _ id))

theorem unroll (M : Ground V) (hi : Check.NatAt V (n+1) i)
    (s : Ask M.toHeadData i q p) (mq : Mem V q M.height) :
    ∃ c, Pos M.toHeadData i q c ∧ ∃ D : Book M.toHeadData c,
      Mem V D.last p ∧ PacketTower.Below V D.last p := by
  obtain ⟨c,_,u⟩ := s
  have a := u.read (num_old M.toHeadData hi) mq
  obtain ⟨g,_,d,l,h⟩ := u.2
  have r := h.2.2.2.2
  obtain ⟨D,e⟩ := makeBook M.toHeadData r (head_at M r (pos_cut a hi))
  exact ⟨c,a,D,e.symm ▸ l,e.symm ▸ h.1.1 _ l⟩

theorem each_iff (M : Ground V) (hi : Check.NatAt V (n+1) i) :
    Each M.toHeadData i ↔ Loose M.toHeadData n := by
  let H := M.toHeadData
  constructor
  · intro s x m
    obtain ⟨q,l,e⟩ := height_open H x m
    obtain ⟨p,d⟩ := s _ e
    obtain ⟨t,u,D,_⟩ := unroll M hi d e
    exact ⟨i,q,t,hi,l,u,D,trivial⟩
  intro s x m
  obtain ⟨z,d⟩ := store_one H M.vl s m
  obtain ⟨p,t,_,u⟩ := d.available hi
  exact ⟨p,t,u.1.2.2.2.1,u⟩

#print axioms head_at
#print axioms ask_def
#print axioms each_iff
end OmegaY.PTO.Gap.Thin.Bare.Reglue
