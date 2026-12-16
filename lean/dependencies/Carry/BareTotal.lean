import Carry.BareSupply

/-! Supply for every address below the external positive block count.
Each room used is transitive, closed under pairs and lies in the common bound. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Endpoint Levels.History
variable {m n : ℕ} {N : U}

def Site (H : HeadData V) (z p : U) :=
  Mem V p z ∧ PacketTower.Below V p z ∧ RoomFor H p ∧ Closed V p

theorem Book.site (D : Book H c) (f : Book.Stop H c b)
    (k : PacketTower.Below V D.last z) : Site H z (D.L b) := by
  have e := D.contains (.inr rfl) f.cap (.inl f.ht)
  rw [←D.end_eq] at e
  exact ⟨k _ e,fun _ m => k _ (D.sub_end f.cap _ m),
    D.room (.inl f.cap) f.ht,((D.space (.inl f.cap) f.ht f.lim).room H).closed H⟩

def Available (H : HeadData V) (z i j : U) :=
  ∃ p t, Site H z p ∧ Keeps H p i j t

theorem Packed.available (s : Packed H z n j) (num : Check.NatAt V (n+1) i) :
    Available H z i j := by
  obtain ⟨c,_,D,k,b,f,i',t,r,u⟩ := s
  obtain rfl := Check.unique H _ num r
  exact ⟨_,t,D.site f k,u⟩

structure Full (H : HeadData V) (N z : U) : Prop where
  len : Mem V N H.height
  give : ∀ i j, Mem V i N → Mem V j H.height → Available H z i j

theorem total (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (h : Check.NatAt V (n+2) N) (s : EarlierBlocks H z (n+1)) : Full H N z := by
  refine ⟨num_old H h,?_⟩
  intro i j l m
  obtain ⟨k,lt,u⟩ := num_before h l
  cases k with
  | zero =>
    obtain ⟨c,_,D,k,b,f,_⟩ := s 0 (by omega) _ m
    have p := D.site f k
    have a := p.2.2.1
    have saved : Saved H H.carrier i j j :=
      ⟨zero_present H u m,old_runs H vl m⟩
    exact ⟨_,_,p,(saved.mono a.2.1).kept a (num_old H u) m (a.1 _ a.2.2 _ m)⟩
  | succ k => exact (s k (by omega) _ m).available u

namespace Full
variable (F : Full H N z)

theorem prior (F : Full H N z) (l : Mem V i N) : Mem V i H.height :=
  H.height_ord.1 _ F.len _ l

theorem give_pos (F : Full H N z) (l : Mem V i N) (m : Mem V j H.height) :
    ∃ t, Pos H i j t := by
  obtain ⟨_,t,_,k⟩ := F.give _ _ l m
  exact ⟨_,k.read (F.prior l) m⟩

theorem support (F : Full H N z) (l : Mem V i N) (m : Pos H i j t) :
    ∃ p, Site H z p ∧ Keeps H p i j t := by
  obtain ⟨p,s,u,k⟩ := F.give _ _ l m.right
  obtain rfl := m.unique (k.read m.left m.right)
  exact ⟨_,u,k⟩

theorem stays (F : Full H N z) (l : Mem V i N) (m : Pos H i j t) : Mem V t z := by
  obtain ⟨p,s,h⟩ := F.support l m
  exact s.2.1 t h.1.2.2.2.1

theorem coded (F : Full H N z) (l : Mem V i N) (m : Pos H i j t) :
    ∃ b, Mem V b z ∧ Graph.Pair V b i j ∧ ∃ w, Mem V w z ∧ Graph.Pair V w b t := by
  obtain ⟨p,s,h⟩ := F.support l m
  have cl := s.2.2.2
  obtain ⟨b,l,d⟩ := cl.pair _ _ h.1.2.1 h.1.2.2.1
  obtain ⟨w,e,f⟩ := cl.pair _ _ l h.1.2.2.2.1
  exact ⟨_,s.2.1 _ l,d,_,s.2.1 _ e,f⟩

theorem small (F : Full H N z) {i j t : X → U}
    (a : Term Γ i) (b : Term Γ j) (d : Term Γ t) :
    Def V Γ (fun y => Mem V (i y) N ∧ Pos H (i y) (j y) (t y)) := by
  refine ((Def.mem a (Term.const N)).and ((Def.mem b (Term.const H.height)).and
    (exists_mem (Term.const z)
      (read_def H (Term.snd _ _) (a.fst id) (b.fst id) (d.fst id))))).congr ?_
  intro x
  constructor
  · rintro ⟨e,m,_,_,_,_,_,_,g,_,p⟩
    exact ⟨e,F.prior e,m,asPrefix.mpr ⟨g,p⟩⟩
  rintro ⟨e,h⟩
  obtain ⟨p,l,k⟩ := F.support e h
  exact ⟨e,h.right,p,l.1,k.1⟩

end Full
#print axioms total
#print axioms Full.small
end OmegaY.PTO.Gap.Thin.Bare.Reglue
