import Carry.BareRequest

/-! Dropping the common set changes the question. Recovering it needs
only a single bounded instance of collection on the old ordinals. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Levels.History
variable {m n : ℕ} {R : U}

def NoBound (H : HeadData V) (n : ℕ) :=
  ∀ j<n-1, ∀ q, Mem V q H.height → ∃ t g d,
    Clock V H.height H.omega (j+1) q t ∧ Runs V t g d ∧
      ∃ v s, Levels.Row V g H.height H.carrier v s

def CollectAt (H : HeadData V) (R : U) :=
  Each H R → ∃ z, Bound H R z

theorem noBound_iff (H : HeadData V) :
    NoBound H (n+2) ↔ Loose H n := by
  constructor
  · intro s
    apply (loose_iff H).mpr
    intro q m
    obtain ⟨c,g,d,h,l,e⟩ := s n (by omega) q m
    obtain ⟨D,_⟩ := makeBook H l e
    exact ⟨c,h,D,trivial⟩
  intro s j l q m
  obtain ⟨t,h,D,_⟩ := Tail.whole s (show j≤n by omega) m
  exact ⟨t,D.g,D.last,h,D.F.run,D.headRow⟩

theorem binds_ask (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (num : Check.NatAt V (n+1) R) (s : Binds H (n+2) z) : Bound H R z := by
  have l := pack_all H vl (n:=n+1) s
  intro q m
  obtain ⟨p,t,f,b⟩ := (l n (by omega) q m).available num
  exact ⟨p,f.1,t,b.1.2.2.2.1,b⟩

theorem union_bounds (M : Ground V) (num : Check.NatAt V (n+1) R)
    (s : Bound M.toHeadData R z) :
    ∃ y, (∀ x, Mem V x y ↔ ∃ w, Mem V w z ∧ Mem V x w) ∧ Binds M.toHeadData (n+2) y := by
  let H := M.toHeadData
  obtain ⟨y,f⟩ := unionSet H z
  refine ⟨y,f,(final_only H).mpr ?_⟩
  intro x l
  obtain ⟨q,p,e⟩ := height_open H x l
  obtain ⟨u,v,w⟩ := s q e
  obtain ⟨t,d,D,_,k⟩ := unroll M num w e
  exact ⟨R,q,t,num,p,d,D,fun a b => (f _).mpr ⟨u,v,k a b⟩⟩

theorem bound_iff (M : Ground V) (num : Check.NatAt V (n+1) R) :
    (∃ z, Bound M.toHeadData R z) ↔ Global M.toHeadData (n+2) := by
  constructor
  · rintro ⟨z,s⟩
    obtain ⟨y,_,f⟩ := union_bounds M num s
    exact (same M (by omega)).mp ⟨y,f⟩
  intro w
  obtain ⟨z,u⟩ := w.localSupply
  exact ⟨z,binds_ask M.toHeadData M.vl num u⟩

theorem one_instance (M : Ground V) (num : Check.NatAt V (n+1) R) :
    HeadClock.Small₂ V (Ask M.toHeadData R) ∧
    (NoBound M.toHeadData (n+2) ↔ Each M.toHeadData R) ∧
    (Global M.toHeadData (n+2) ↔
      NoBound M.toHeadData (n+2) ∧ CollectAt M.toHeadData R) := by
  have eq := (noBound_iff M.toHeadData).trans (each_iff M num).symm
  refine ⟨ask_def _ _,eq,?_⟩
  rw [←bound_iff M num,eq]
  exact ⟨fun ⟨z,f⟩ => ⟨fun q m => (f q m).imp fun _ k => k.2,fun _ => ⟨z,f⟩⟩,
    fun ⟨s,k⟩ => k s⟩

theorem witness_inside (M : Ground V) (num : Check.NatAt V (n+1) R)
    (g : Realizes M.toHeadData (n+2) c h t) :
    Bound M.toHeadData R t ∧
    ∀ z, Bound M.toHeadData R z → ∀ x, Mem V x t → ∃ p, Mem V p z ∧ Mem V x p := by
  refine ⟨binds_ask M.toHeadData M.vl num (realize_binds g (fun _ a => a)),?_⟩
  intro z b x m
  obtain ⟨u,k,d⟩ := union_bounds M num b
  exact (k _).mp (((least M.toHeadData M.vl g).mp d) _ m)

#print axioms noBound_iff
#print axioms one_instance
#print axioms witness_inside
end OmegaY.PTO.Gap.Thin.Bare.Reglue
