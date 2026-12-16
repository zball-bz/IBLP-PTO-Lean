/-
Some proof steps adapted from Gap/HistorySlice in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareOrder

/-! The witnesses on the first block already have codes in the old head.
Only old replacement and separation are used in these two steps. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r t u v w x y z : U}


open Levels.History

theorem zero_rows (M : Head.Model V) (i t : U) :
    ∃ g, ∀ p, Mem V p g ↔ ∃ j, Mem V j t ∧ Index.Triple V p i j j := by
  let φ := Index.triple 1 8 0 0
  have f (k : ℕ) (h : k = 3 ∨ k = 4) : ¬φ.free false k := by
    rintro a
    simp only [φ,Index.triple,free,forall_const] at a
    rcases a with ⟨_,m|m⟩ <;> have := Pure.pair_slots _ _ _ _ m <;> omega
  let σ := update (fun _ => i) 2 t
  have h := M.replace φ (tripleM _ _ _ _) (f 3 (.inl rfl)) (f 4 (.inr rfl))
    σ (fun _ _ => False)
  simp (disch := decide) only [φ,Index.triple_real,σ,update_self,update_of_ne] at h
  apply h
  intro j _
  obtain ⟨q,b⟩ := Image.pair M i j
  obtain ⟨p,e⟩ := Image.pair M q j
  refine ⟨p,fun u => ⟨?_,fun s => s.symm ▸ ⟨q,b,e⟩⟩⟩
  rintro ⟨r,f,d⟩
  obtain rfl := Image.pair_unique M f b
  exact Image.pair_unique M d e

theorem zero_present (H : HeadData V) (hi : Index.Zero V i) (mt : Mem V t H.height) :
    Present V H.carrier H.height i t t := by
  have mi := H.height_ord.1 _ (omega_below H) _ (numeral H (n:=0) hi)
  let I : Old V := ⟨i,((H.ordinals _).mp mi).1⟩
  let T : Old V := ⟨t,((H.ordinals _).mp mt).1⟩
  obtain ⟨g,h⟩ := zero_rows H.model I T
  have signs (x) (p : Mem V x g.val) :
      ∃ j, Mem V j t ∧ Index.Triple V x i j j := by
    let X : Old V := ⟨x,H.closed g.property p⟩
    obtain ⟨j,m,b,k,l⟩ := (h X).mp p
    exact ⟨j.val,m,b.val,(Image.pair_part H _ _ _).mp k,(Image.pair_part H _ _ _).mp l⟩
  have form {x y z} (v : Index.Row V g.val x y z) : x=i ∧ y=z := by
    obtain ⟨p,m,r⟩ := v
    obtain ⟨j,_,e⟩ := signs p m
    obtain ⟨rfl,rfl,rfl⟩ := r.injective e
    exact ⟨rfl,rfl⟩
  have full (j) (m : Mem V j t) : Index.Row V g.val i j j := by
    let J : Old V := ⟨j,H.closed T.property m⟩
    obtain ⟨q,b⟩ := Image.pair H.model I J
    obtain ⟨p,l⟩ := Image.pair H.model q J
    exact ⟨p.val,(h _).mpr ⟨J,m,q,b,l⟩,q.val,(Image.pair_part H _ _ _).mp b,
      (Image.pair_part H _ _ _).mp l⟩
  refine ⟨g.val,(H.old _).mp g.property,((H.ordinals _).mp mt).2,?_,?_,?_,?_⟩
  · intro x m
    obtain ⟨j,l,q⟩ := signs x m
    exact ⟨_,_,_,⟨H.height_ord.1 _ mt _ l,.inr ⟨rfl,l⟩⟩,l,q⟩
  · rintro x y ⟨_,d⟩
    obtain ⟨rfl,l⟩ := d.resolve_left (hi _)
    exact ⟨_,full y l⟩
  · exact fun x m => ⟨_,_,full x m⟩
  intro x y z h u v w e
  obtain ⟨rfl,rfl⟩ := form h
  obtain ⟨rfl,rfl⟩ := form e
  simp [Index.Before,irreflexive H]

theorem old_slice (M : Head.Model V) (g i : U) :
    ∃ k, Slice V g i k := by
  let φ := alt (.ex 8 (.and (bel 8 10) (.all 9 (.imp (bel 9 0) (bel 8 9)))))
    (.all 9 (.imp (bel 9 0) (bel 10 9)))
  have m : Matrix false φ := Val.alt_matrix
    (Val.ex_matrix _ (.both (.mem _ _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.mem _ _)))))
    (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.mem _ _)))
  have fresh : ¬φ.free false 2 := by simp [φ,alt,Formula.all,Formula.imp,bel,free]
  let σ : ℕ → U := update (fun _ => g) 10 i
  obtain ⟨k,h⟩ := M.separate φ m fresh σ (fun _ _ => False)
  simp (disch := decide) only [φ,real_alt,Real,real_all,real_imp,bel,Mem,σ,update_self,update_of_ne] at h
  refine ⟨k,fun x => (h _).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · rintro (⟨y,l,r⟩|l)
    · exact ⟨y,.inl l,r⟩
    exact ⟨i,.inr rfl,l⟩
  rintro ⟨y,m|rfl,r⟩
  · exact .inl ⟨y,m,r⟩
  exact .inr r

theorem old_runs (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (m : Mem V t H.height) :
    ∃ g, Mem V g H.carrier ∧ ∃ d, Mem V d H.carrier ∧ Runs V t g d := by
  let i := HeadClock.asOrd H ⟨t,((H.ordinals _).mp m).1⟩ ((H.height_iff _).mp m)
  obtain ⟨d,v,w,c,g,b,r,e⟩ := HeadClock.early_exists H vl i
  obtain ⟨k,s⟩ := old_slice H.model g (HeadClock.obj H i)
  exact ⟨k.val,(H.old _).mp k.property,d.val,(H.old _).mp d.property,
    HullCatalog.transfer H (s.run r e)⟩

#print axioms zero_present
#print axioms old_runs
end OmegaY.PTO.Gap.Thin.Bare.Reglue
