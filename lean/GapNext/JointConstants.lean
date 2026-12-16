import GapNext.JointCarrier

/-! The direct limit has distinguished parameters for the head, its height
and its omega. They agree with every source chart. No boundedness of the union is used. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
open Bare Bare.Reglue
variable {K : Ground V}
namespace Diagram
variable (F : Diagram K) {b c d : Limit K.toHeadData}
noncomputable section

def start (K : Ground V) := (cofinal K (zero K.toHeadData)).choose

def carrier := F.put (start K) (F (start K)).M.head.carrier
def height := F.put (start K) (F (start K)).M.head.height
def omega := F.put (start K) (F (start K)).M.head.omega

theorem stable (f : ∀ b, (F b).S.Obj)
    (p : ∀ b c, ∀ h : b ≤ c, (F b).up (F c) h (f b)=f c) (b : Limit K.toHeadData) :
    F.put b (f b) = F.put (start K) (f (start K)) :=
  (F.equal (le_max_left ..) (le_max_right ..)).mpr ((p _ _ _).trans (p _ _ _).symm)

theorem body (b : Limit K.toHeadData) : F.put b (F b).M.head.carrier = F.carrier :=
  F.stable _ (fun _ _ h => Patch.up_carrier _ _ h) b
theorem ht (b : Limit K.toHeadData) : F.put b (F b).M.head.height = F.height :=
  F.stable _ (fun _ _ h => Patch.up_height _ _ h) b
theorem om (b : Limit K.toHeadData) : F.put b (F b).M.head.omega = F.omega :=
  F.stable _ (fun _ _ h => Patch.up_omega _ _ h) b

def rel : ℕ → F.Obj → F.Obj → Prop
  | 0 => F.E
  | 1 => fun x _ => F.E x F.omega
  | 3 => fun x _ => x = F.carrier
  | 5 => fun x _ => x = F.height
  | 7 => fun x _ => x = F.omega
  | 9 => fun x _ => F.E x F.carrier
  | _ => fun _ _ => False

def emb (b : Limit K.toHeadData) : (F b).S.Obj ↪ F.Obj := ⟨F.put b,F.inject b⟩

theorem faithful (b : Limit K.toHeadData) (x y : (F b).S.Obj) :
    Mem (F b).P x y ↔ Mem F.rel (F.emb b x) (F.emb b y) := F.mem b x y

theorem preimage (b : Limit K.toHeadData) (x : (F b).S.Obj) (z : F.Obj)
    (l : Mem F.rel z (F.emb b x)) : ∃ y, F.emb b y=z := F.down b x z l

theorem inductive_iff (b : Limit K.toHeadData) (x : (F b).S.Obj) :
    Head.Inductive (F b).P x ↔ Head.Inductive F.rel (F.put b x) := by
  constructor
  · rintro ⟨⟨u,h,n⟩,s⟩
    refine ⟨⟨_,(F.mem b _ _).mp h,?_⟩,?_⟩
    · intro v m
      obtain ⟨_,l,_⟩ := (F.members b _ _).mp m
      exact n _ l
    intro y m
    obtain ⟨v,p,rfl⟩ := (F.members b _ _).mp m
    obtain ⟨z,l,d⟩ := s _ p
    refine ⟨_,(F.mem b _ _).mp l,?_⟩
    intro t
    constructor
    · intro r
      obtain ⟨w,e,rfl⟩ := (F.members b _ _).mp r
      exact ((d _).mp e).imp (F.mem b _ _).mp (congrArg _)
    rintro (a|rfl)
    · obtain ⟨w,e,rfl⟩ := (F.members b _ _).mp a
      exact (F.mem b _ _).mp ((d _).mpr (.inl e))
    exact (F.mem b _ _).mp ((d _).mpr (.inr rfl))
  rintro ⟨⟨u,h,n⟩,s⟩
  obtain ⟨v,p,rfl⟩ := (F.members b _ _).mp h
  refine ⟨⟨_,p,fun _ t => n _ ((F.mem _ _ _).mp t)⟩,?_⟩
  intro y m
  obtain ⟨z,l,d⟩ := s _ ((F.mem _ _ _).mp m)
  obtain ⟨w,e,rfl⟩ := (F.members b _ _).mp l
  exact ⟨w,e,fun t => (F.mem b _ _).trans ((d _).trans
    (or_congr (F.mem b _ _).symm (F.inject b).eq_iff))⟩

theorem least : Head.Omega F.rel F.omega := by
  refine ⟨(F.inductive_iff (start K) _).mp (F (start K)).M.head.least.1,?_⟩
  intro x h y m
  obtain ⟨b,z,rfl⟩ := F.represented x
  rw [←F.om b] at m
  obtain ⟨w,t,rfl⟩ := (F.members b _ _).mp m
  exact (F.mem _ _ _).mp ((F b).M.head.least.2 _ ((F.inductive_iff b z).mpr h) _ t)

#print axioms least
end
end Diagram
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

