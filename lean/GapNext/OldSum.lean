import GapNext.Room

/-! A certified sum of two old ordinals is still old. The ranking
transfer below adapts old_product in OneYTruth/BareGap/Old.lean,
Phyrion1343/WO-PTO-Lean revision b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Here the domain is a disjoint
union tagged by the actual zero and one rather than a product. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g h i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K L P R S T W : U}


theorem old_sum (H : HeadData V) (ma : Mem V a H.height) (mb : Mem V b H.height) :
    ∃ c, Mem V c H.height ∧ Index.Plus V a b c := by
  let A : Old V := ⟨a,((H.ordinals _).mp ma).1⟩
  let B : Old V := ⟨b,((H.ordinals _).mp mb).1⟩
  obtain ⟨z,k,zz⟩ := PacketTower.zero H
  obtain ⟨s,m,ss⟩ := Check.in_omega H 1
  have one := is_one m
  have oz := H.height_ord.1 _ (omega_below H) _ k
  have ot := num_old H m
  let Z : Old V := ⟨z,((H.ordinals _).mp oz).1⟩
  let S : Old V := ⟨s,((H.ordinals _).mp ot).1⟩
  obtain ⟨w,d⟩ := PairLex.sumDomain H.model ((H.height_iff Z).mp oz)
    ((H.height_iff S).mp ot) (show Mem V z s from zero_in_one H zz one)
    ((H.height_iff A).mp ma) ((H.height_iff B).mp mb)
  have p := d.pairs
  obtain ⟨r,e⟩ := PairLex.edges H.model w
  obtain ⟨C,h⟩ := PairLex.height H.model p e
  have co := PairLex.Size.ord H.model p (y := C) ⟨r,e,h⟩
  have mc := (H.height_iff C).mpr co
  obtain ⟨g,dom,rank⟩ := rank_graph H.model p e
  have dm := (Image.onDomain_part H g w).mp dom
  have draws : HeadClock.Draws V w.val (Index.Point V false a b) := by
    intro t
    constructor
    · intro mt
      rcases (d.spec ⟨t,H.closed w.property mt⟩).mp mt with ⟨i,u,q⟩|⟨j,v,q⟩
      · exact ⟨_,_,(Image.pair_part H _ _ _).mp q,.inl ⟨zz,u⟩⟩
      exact ⟨_,_,(Image.pair_part H _ _ _).mp q,.inr ⟨one,v⟩⟩
    rintro ⟨i,j,q,(⟨mi,mj⟩|⟨mi,mj⟩)⟩
    · obtain rfl := zero_eq H mi zz
      let J : Old V := ⟨j,H.closed A.property mj⟩
      obtain ⟨t',q'⟩ := Image.pair H.model Z J
      have l : Mem V t'.val w.val := (d.spec t').mpr (.inl ⟨J,mj,q'⟩)
      exact (Val.Bounded.pair_unique H q ((Image.pair_part H _ _ _).mp q')).symm ▸ l
    obtain rfl := one_eq H mi one
    let J : Old V := ⟨j,H.closed B.property mj⟩
    obtain ⟨t',q'⟩ := Image.pair H.model S J
    have l : Mem V t'.val w.val := (d.spec t').mpr (.inr ⟨J,mj,q'⟩)
    exact (Val.Bounded.pair_unique H q ((Image.pair_part H _ _ _).mp q')).symm ▸ l
  have onto : Graph.Onto V g.val C.val := by
    intro y
    constructor
    · intro m
      let Y : Old V := ⟨y,H.closed C.property m⟩
      obtain ⟨x,t⟩ := (h Y).mp m
      exact ⟨_,(Image.entry_part H g x Y).mp ((rank x Y).mpr t)⟩
    rintro ⟨x,k⟩
    obtain ⟨u,v⟩ := Image.old_coords H g k
    exact (h ⟨y,v⟩).mpr ⟨⟨x,u⟩,(rank _ _).mp ((Image.entry_part H _ _ _).mpr k)⟩
  have pairsl := HeadClock.point_pairs ((H.ordinals _).mp ma).2 ((H.ordinals _).mp mb).2 draws
  have edges : PairLex.Edges V w.val r.val := by
    have side (x y : Old V) :
        PairLex.Lt (part V) x y ↔ PairLex.Lt V x.val y.val := by
      constructor
      · rintro ⟨i,j,k,l,q,t,f⟩
        exact ⟨_,_,_,_,(Image.pair_part H _ _ _).mp q,(Image.pair_part H _ _ _).mp t,
          f.imp id (fun u => ⟨congrArg Subtype.val u.1,u.2⟩)⟩
      rintro ⟨i,j,k,l,q,t,f⟩
      have pairOld {z : Old V} {u v} (p : Graph.Pair V z.val u v) :
          ∃ a b : Old V, Graph.Pair (part V) z a b ∧ a.val = u ∧ b.val = v := by
        obtain ⟨s,m,n⟩ := p.coords.mpr (.inl (rfl : u = u))
        obtain ⟨d,k,l⟩ := p.coords.mpr (.inr (rfl : v = v))
        exact ⟨⟨_,H.closed (H.closed z.property m) n⟩,⟨_,H.closed (H.closed z.property k) l⟩,
          (Image.pair_part H _ _ _).mpr p,rfl,rfl⟩
      obtain ⟨i',j',p,rfl,rfl⟩ := pairOld q
      obtain ⟨k',l',s,rfl,rfl⟩ := pairOld t
      exact ⟨_,_,_,_,p,s,f.imp id (fun u => ⟨Subtype.ext u.1,u.2⟩)⟩
    intro x y
    constructor
    · intro t
      obtain ⟨u,v⟩ := Image.old_coords H r t
      obtain ⟨mx,my,l⟩ := (e ⟨x,u⟩ ⟨y,v⟩).mp ((Image.entry_part H _ _ _).mpr t)
      exact ⟨mx,my,(side _ _).mp l⟩
    rintro ⟨mx,my,l⟩
    let X : Old V := ⟨x,H.closed w.property mx⟩
    let Y : Old V := ⟨y,H.closed w.property my⟩
    exact (Image.entry_part H _ X Y).mp ((e X Y).mpr ⟨mx,my,(side X Y).mpr l⟩)
  have good : SetRank.Good V w.val r.val g.val := by
    intro x y t
    obtain ⟨u,v⟩ := Image.old_coords H g t
    let X : Old V := ⟨x,u⟩
    let Y : Old V := ⟨y,v⟩
    have val := (rank X Y).mp ((Image.entry_part H _ X Y).mpr t)
    refine ⟨val.mem,fun i m _ => ?_,fun j => ?_⟩
    · obtain ⟨z,k,_⟩ := dm.2 i m
      exact ⟨_,k⟩
    have pred := SetRank.Value.predecessors H.model (PairLex.minima H.model p e) val
    constructor
    · intro m
      let J : Old V := ⟨j,H.closed Y.property m⟩
      obtain ⟨i,mi,f,l⟩ := (pred J).mp m
      exact ⟨_,mi,(Image.entry_part H _ _ _).mp f,(Image.entry_part H _ _ _).mp ((rank _ _).mpr l)⟩
    rintro ⟨i,mi,f,l⟩
    let I : Old V := ⟨i,H.closed w.property mi⟩
    let J : Old V := ⟨j,(Image.old_coords H g l).2⟩
    exact (pred J).mpr ⟨I,mi,(Image.entry_part H _ I X).mpr f,
      (rank _ _).mp ((Image.entry_part H _ I J).mpr l)⟩
  have rr : HeadClock.Ranking V w.val r.val g.val C.val := ⟨dm,onto,good,edges,pairsl⟩
  exact ⟨_,mc,((H.ordinals _).mp ma).2,((H.ordinals _).mp mb).2,rr.ord,rr.iso H draws⟩


#print axioms old_sum
end GapStudy.GapNext

