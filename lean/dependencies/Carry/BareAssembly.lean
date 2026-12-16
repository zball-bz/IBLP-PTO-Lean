import Carry.BareUnion

/-! A common set bounding the indicated local carriers already contains
the entire terminal union as a subset. No additional collection axiom. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


variable {m n : ℕ} {N : U}

def Binds (H : HeadData V) (n : ℕ) (z : U) :=
  ∀ j<n-1, Piece V H.height H.carrier H.omega z (j+1)

def Realizes (H : HeadData V) (n : ℕ) (c g t : U) :=
  (∃ N, Check.NatAt V n N ∧ Index.Times V H.height N c) ∧
   Strict V c g t ∧ Anchor V H.height H.carrier c g t

theorem realize_iff : Global H n ↔ ∃ c g t, Realizes H n c g t := by
  constructor
  · rintro ⟨N,c,g,t,h,p,s,a⟩
    exact ⟨c,g,t,⟨N,h,p⟩,s,a⟩
  rintro ⟨c,g,t,⟨N,h,p⟩,s,a⟩
  exact ⟨N,c,g,t,h,p,s,a⟩

theorem assemble (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (e : Binds H (n+2) z) :
    ∃ c g t, Realizes H (n+2) c g t ∧ PacketTower.Below V t z := by
  obtain ⟨N,h,_⟩ := Check.in_omega H (n+2)
  have packed := pack_all H vl (n:=n+1) e
  have F := total H vl h packed
  obtain ⟨c,p⟩ := F.domain
  have op := F.product p
  obtain ⟨g,t,s,k⟩ := (F.census p).complete op.2.2.1
  refine ⟨c,g,t,⟨⟨N,h,op⟩,s,.inr ?_⟩,k⟩
  have m := above_height H h (by omega) op
  obtain ⟨b,l,d,_,r,⟨v,w,x⟩,_⟩ := e 0 (by omega) _ (omega_below H)
  obtain ⟨u,_,log⟩ := Levels.History.restrict H r x
  obtain ⟨a,y,t⟩ := log.2.2.2.2
  exact ⟨a,y,(s.coherent H m log (.inr rfl) _ _ _).mpr t⟩

theorem realize_binds (u : Realizes H n c h t) (w : PacketTower.Below V t z) :
    Binds H n z := by
  obtain ⟨⟨N,k,op⟩,s,a⟩ := u
  intro j l q m
  obtain ⟨x,y,e,f⟩ := local_clock H k op j l q m
  obtain ⟨d,b,r,g,p⟩ := s.cut H y
  refine ⟨x,d,b,f,g,?_,fun i u => w _ (p _ u)⟩
  rcases a with ⟨rfl,_⟩|⟨v,t,l⟩
  · exact (irreflexive H _ (e.down g.1 y)).elim
  exact ⟨v,t,(r.same e _ _ _).mp l⟩

theorem Realizes.unique (u : Realizes H n c h t) (v : Realizes H n a k d) :
    c=a ∧ h=k ∧ t=d := by
  obtain ⟨⟨N,s,p⟩,z,_⟩ := u
  obtain ⟨⟨M,r,q⟩,w,_⟩ := v
  obtain rfl := Check.unique H n s r
  have g : PacketTower.Below V c a := PacketTower.monotone H p q (fun _ h => h) (fun _ h => h)
  have f : PacketTower.Below V a c := PacketTower.monotone H q p (fun _ h => h) (fun _ h => h)
  obtain rfl := Check.ext H c a (fun i => ⟨g i,f i⟩)
  exact ⟨rfl,z.unique H w⟩

theorem least (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (r : Realizes H (n+2) c h t) : Binds H (n+2) z ↔ PacketTower.Below V t z := by
  refine ⟨fun u => ?_,realize_binds r⟩
  obtain ⟨_,_,_,v,p⟩ := assemble H vl u
  obtain ⟨rfl,rfl,rfl⟩ := r.unique v
  exact p

theorem same (M : Ground V) (hn : 0 < n) :
    LocalSupply M.toHeadData n ↔ Global M.toHeadData n := by
  refine ⟨fun h => ?_,Global.localSupply⟩
  match n with
  | 0 => omega
  | 1 => exact first M
  | m+2 =>
    obtain ⟨z,f⟩ := h
    obtain ⟨c,g,t,r,_⟩ := assemble M.toHeadData M.vl (n:=m) (z:=z) f
    exact realize_iff.mpr ⟨c,g,t,r⟩

#print axioms assemble
#print axioms Realizes.unique
#print axioms least
#print axioms same
end OmegaY.PTO.Gap.Thin.Bare.Reglue
