import KPLevels.Skolem

/-! The restricted membership relation is extensional. Pair and
sum requests, including a witness inside the union, ensure that
after collapse the carrier is again suitable for testing history. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

def ExtPart (V : Relation U) (d : U) :=
  ∀ x, Mem V x d → ∀ y, Mem V y d → (∀ z, Mem V z d → (Mem V z x ↔ Mem V z y)) → x=y

structure Elementary (V : Relation U) (c d : U) : Prop where
  sub : Sub V d c
  ext : ExtPart V d
  pair : ∀ x, Mem V x d → ∀ y, Mem V y d → ∃ z, Mem V z d ∧ Graph.Pair V z x y
  double : ∀ x, Mem V x d → ∀ y, Mem V y d → ∃ z, Mem V z d ∧ KDouble V z x y
  sum : ∀ x, Mem V x d → ∃ y, Mem V y d ∧ SumOf V x y
  middle : ∀ x, Mem V x d → ∀ y, Mem V y d →
    (∃ z, Mem V z x ∧ Mem V y z) → ∃ z, Mem V z d ∧ Mem V z x ∧ Mem V y z

namespace Request
variable [Nonempty U]
def double (V : Relation U) : Request V := ⟨fun x y z => KDouble V z x y,
  fun u v w => check_KDouble w u v⟩
def pair (V : Relation U) : Request V := ⟨fun x y z => Graph.Pair V z x y,
  fun u v w => PacketTower.pair w u v⟩
def sum (V : Relation U) : Request V := ⟨fun x _ z => SumOf V x z,
  fun u _ w => check_SumOf u w⟩
def middle (V : Relation U) : Request V := ⟨fun x y z => Mem V z x ∧ Mem V y z,
  fun u v w => (Def.mem w u).and (Def.mem v w)⟩
def apart (V : Relation U) : Request V := ⟨fun x y z => ¬ (Mem V z x ↔ Mem V z y),
  fun u v w => ((Def.mem w u).iff (Def.mem w v)).neg⟩
def const (V : Relation U) (a : U) : Request V := ⟨fun _ _ z => z=a,
  fun _ _ w => Def.eq w (.const _)⟩
def basics (V : Relation U) : List (Request V) :=
  [double V, pair V, sum V, middle V, apart V]

theorem elementary (M : KP V) (s : SafeHull V c) (k : Sub V d c)
    (m : Meets V c d (basics V)) : Elementary V c d := by
  have a := m (double V) (by simp [basics])
  have b := m (pair V) (by simp [basics])
  have e := m (sum V) (by simp [basics])
  have t := m (middle V) (by simp [basics])
  have p := m (apart V) (by simp [basics])
  refine ⟨k,?_,fun x u y v => b _ u _ v (s.closed.pair _ _ (k _ u) (k _ v)),
    fun x u y v => a _ u _ v (s.2.2 _ (k _ u) _ (k _ v)),
    fun x u => e _ u _ u (s.2.1 _ (k _ u)),?_⟩
  · intro x u y v q
    apply M.facts.ext
    intro z
    by_contra diff
    have l : Mem V z c := by
      by_contra h
      exact diff (iff_of_false (fun m => h (s.1 _ (k _ u) _ m)) (fun m => h (s.1 _ (k _ v) _ m)))
    obtain ⟨z',n,r⟩ := p _ u _ v ⟨z,l,diff⟩
    exact r (q _ n)
  rintro x u y v ⟨z,l,w⟩
  exact t _ u _ v ⟨z,s.1 _ (k _ u) _ l,l,w⟩

omit [Nonempty U] in
theorem take_const (m : CoversRequest V c d (const V a)) (e : Mem V x d) (l : Mem V a c) :
    Mem V a d := by
  obtain ⟨z,k,q⟩ := m x e x e ⟨a,l,rfl⟩
  have h : z=a := q
  exact h ▸ k

end Request

theorem Core.small_core (H : Core V) [Nonempty U] (l : Constructible Truth.checks V)
    (s : SafeHull V c) (w0 : Mem V H.omega c) (i0 : Mem V i c) (g0 : Mem V g c)
    (x0 : Mem V x c) (r0 : Mem V r c) (S : List (Request V)) :
    ∃d f, Elementary V c d ∧ Mem V H.omega d ∧ Sub V H.omega d ∧ Mem V i d ∧
      Mem V g d ∧ Mem V x d ∧ Mem V r d ∧ Injection V d H.omega f ∧ Meets V c d S := by
  let A := [Request.const V H.omega,Request.const V i,Request.const V g,
    Request.const V x,Request.const V r]
  obtain ⟨d,f,k,u,e,h⟩ := H.small_hull l (s.1 _ w0) (Request.basics V ++ A ++ S)
  have p : Meets V c d (Request.basics V) := fun _ m => h _ (by simp [m])
  have t : Meets V c d A := fun _ m => h _ (by simp [m])
  have q : Meets V c d S := fun _ m => h _ (by simp [m])
  obtain ⟨a,b,_⟩ := H.least.1.1
  have take {x} (l : Mem V x c) (m : Request.const V x ∈ A) :=
    Request.take_const (t _ m) (u _ b) l
  exact ⟨d,f,Request.elementary H.kp s k p,take w0 (by simp [A]),u,
    take i0 (by simp [A]),take g0 (by simp [A]),take x0 (by simp [A]),
    take r0 (by simp [A]),e,q⟩

#print axioms Core.small_core
end
end GapStudy.Separation
