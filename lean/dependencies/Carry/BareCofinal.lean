import Carry.BareLast

/-! One cofinal supply in the last block suffices. The forward direction
also gives the exact trace on the old ordinal coordinates. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Endpoint
variable {m n : ℕ} {P : U → Prop}

def Pieces (H : HeadData V) (n : ℕ) (P : U → Prop) :=
  ∀ q, Mem V q H.height → ∃ c, Clock V H.height H.omega (n+1) q c ∧
    ∃ D : Book H c, P D.last

theorem clock_end (H : HeadData V) (h : Clock V H.height H.omega (n+1) q c) :
    ∃ i l, Check.NatAt V (n+1) i ∧ Mem V q l ∧ Pos H i l c := by
  obtain ⟨S⟩ := plan h
  obtain ⟨a,_,_,d,_⟩ := cells H S.square
  obtain ⟨_,v⟩ := Sheet.locate S (x:=q) (.inr rfl) d
  obtain ⟨_,t,_⟩ := Sheet.address S d v
  have m := ((S.full.typed t).1.2.resolve_left (irreflexive H _)).2
  exact ⟨S.R,S.l,S.number,m,num_old H S.number,S.cap,S.full.ord,S.full.graph,
    S.full.clean,S.full.total,S.full.onto,S.full.cmp⟩

theorem cofinal (H : HeadData V)
    (down : ∀ x y, PacketTower.Below V x y → P y → P x) :
    Pieces H n P ↔ Tail H n P := by
  constructor
  · intro s x m
    obtain ⟨c,h,D,q⟩ := s x m
    obtain ⟨i,l,u,e,v⟩ := clock_end H h
    exact ⟨i,l,c,u,e,v,D,q⟩
  intro s x m
  obtain ⟨t,f,D,r,k,e⟩ := s.whole le_rfl m
  exact ⟨t,f,D,down _ _ e k⟩

theorem last_piece (H : HeadData V) : Piece V H.height H.carrier H.omega z (n+1) ↔
    Tail H n (fun a => PacketTower.Below V a z) := by
  rw [←cofinal H (fun _ _ l e i m => e i (l i m))]
  constructor
  · intro p q m
    obtain ⟨c,g,d,l,r,a,t⟩ := p q m
    obtain ⟨D,e⟩ := makeBook H r a
    exact ⟨c,l,D,e.symm ▸ t⟩
  intro p q m
  obtain ⟨c,l,D,t⟩ := p q m
  exact ⟨c,D.g,_,l,D.F.run,D.headRow,t⟩

theorem final_only (H : HeadData V) :
    Binds H (n+2) z ↔ Tail H n (fun a => PacketTower.Below V a z) := by
  refine ⟨fun b => (last_piece H).mp (b n (by omega)),?_⟩
  intro s m l q r
  obtain ⟨t,f,D,k,h,e⟩ := s.whole (show m≤n by omega) r
  exact ⟨t,D.g,D.last,f,D.F.run,D.headRow,fun _ w => h _ (e _ w)⟩

theorem arbitrary_end (H : HeadData V) (vl : Constructible Truth.checks (part V)) :
    Global H (n+2) ↔ ∃ z, Tail H n (fun a => PacketTower.Below V a z) := by
  refine ⟨fun g => ?_,?_⟩
  · obtain ⟨z,h⟩ := g.localSupply
    exact ⟨z,(final_only H).mp h⟩
  rintro ⟨z,u⟩
  obtain ⟨c,g,t,v,_⟩ := assemble H vl ((final_only H).mpr u)
  exact realize_iff.mpr ⟨c,g,t,v⟩

theorem loose_iff (H : HeadData V) :
    Loose H n ↔ Pieces H n (fun _ => True) := (cofinal H (fun _ _ _ h => h)).symm

theorem store_one (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (u : Loose H n) (m : Mem V q H.height) :
    ∃ z, Packed H z n q := by
  obtain ⟨c,h,D,_⟩ := (loose_iff H).mp u q m
  obtain ⟨i,j,num,_,v⟩ := clock_end H h
  have prev : EarlierBlocks H D.last n :=
    pack_all H vl (fun _ l => D.all_earlier v num l)
  obtain ⟨S⟩ := plan h
  obtain ⟨a,b,d,e,f,l,ab,bd⟩ := cells H S.square
  obtain ⟨y,_,s,r,_,_,k⟩ := Sheet.cover S D vl prev m e f l ab bd
  exact ⟨D.last,c,h,D,(fun _ v => v),y,Sheet.target S l s,S.R,r,S.number,k⟩

#print axioms arbitrary_end
#print axioms final_only
#print axioms store_one
end OmegaY.PTO.Gap.Thin.Bare.Reglue
