import Carry.BareLedger

/-! For any particular local book, bounded induction through the
specified old ordinal suffices. No induction on external histories. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Endpoint
variable {m n : ℕ}

def EarlierBlocks (H : HeadData V) (z : U) (n : ℕ) :=
  ∀ m<n, ∀ x, Mem V x H.height → Packed H z m x

namespace Sheet
variable (S : Plan H n q c) (D : Book H c)

theorem earlier (vl : Constructible Truth.checks (part V)) (early : EarlierBlocks H z n)
    (o : OpenCell V S.D a) (e : Time S a x p)
    (u : Index.Row V S.full.graph S.R x t)
    (prior : ∀ y, Mem V y x → Done S D d y) : HaveBefore H (D.L p) t := by
  have fp := target S o e
  intro i j r v m
  rcases (v.cmp (read S u)).2.mp m with w | ⟨rfl,h⟩
  · obtain ⟨l,lt,num⟩ := num_before S.number w
    cases l with
    | zero => exact (old_saved H vl v num).mono (D.room (.inl fp.cap) fp.ht).2.1
    | succ l =>
      exact (early l (by omega) j v.right).transport D num v fp.cap
        (fun _ h => prev S o e (by omega) h)
  obtain ⟨b,_,s,r',_,g,k⟩ := prior j h
  obtain rfl := v.unique (read S g)
  exact k.saved.mono (D.F.nested H _ _ (compare S s e (.inl h)) (.inl fp.cap))

theorem cover (vl : Constructible Truth.checks (part V)) (early : EarlierBlocks H z n)
    (mq : Mem V q H.height)
    (a' : OpenCell V S.D a) (b' : OpenCell V S.D b) (d' : OpenCell V S.D d)
    (ab : Mem V a b) (bd : Mem V b d) : Done S D d q := by
  have oq := PairLex.member_ord H.height_ord mq
  refine PacketTower.induction H oq (done_def S D d) ?_ q (.inr rfl)
  intro x mx ih
  obtain ⟨p,ep⟩ := locate S mx a'
  obtain ⟨r,er⟩ := locate S mx b'
  obtain ⟨y,ey⟩ := locate S mx d'
  obtain ⟨t,u,l⟩ := address S a' ep
  have fine := target S d' ey
  exact ⟨y,fine.cap,ey,t,(S.full.typed u).2,u,
    D.place (read S u) (height S u) l (compare S ep er (.inr ⟨rfl,ab⟩))
      (compare S er ey (.inr ⟨rfl,bd⟩)) (target S a' ep) (target S b' er)
      fine (earlier S D vl early a' ep u ih)⟩

end Sheet

theorem pack_one (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (piece : Piece V H.height H.carrier H.omega z (n+1))
    (early : EarlierBlocks H z n) (mq : Mem V q H.height) : Packed H z n q := by
  obtain ⟨c,g,last,clock,log,⟨v,t,h⟩,cap⟩ := piece q mq
  obtain ⟨S⟩ := plan clock
  obtain ⟨L,F⟩ := family H log
  let D : Book H c := ⟨g,last,L,F,(F.unique h).symm,(log.2.2.2.1 _ _ _ _ h).1⟩
  obtain ⟨a,b,d,e,f,l,ab,bd⟩ := cells H S.square
  obtain ⟨y,_,s,r,_,_,k⟩ := Sheet.cover S D vl early mq e f l ab bd
  exact ⟨c,clock,D,cap,y,Sheet.target S l s,S.R,r,S.number,k⟩

theorem pack_all (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (pieces : ∀ j<n, Piece V H.height H.carrier H.omega z (j+1)) :
    EarlierBlocks H z n := by
  induction n with
  | zero => intro i l;omega
  | succ n ih =>
    have earlier := ih fun i l => pieces i (by omega)
    intro i l
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with lt|rfl
    · exact earlier i lt
    exact fun _ m => pack_one H vl (pieces _ l) earlier m

#print axioms pack_all
end OmegaY.PTO.Gap.Thin.Bare.Reglue
