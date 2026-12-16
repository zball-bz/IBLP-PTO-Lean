import ZThree.QueryKeys

/-! A request table on bounded address keys, and its domain,
fit into any containing limit stage above omega. Its values are
allowed to be arbitrary objects of that stage. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

open Terms
variable {S : Space D}

theorem IsKey.small (d' : IsKey t n d) : Inside (counts D) d := by
  rcases d' with rfl|⟨i,_,rfl|rfl|rfl⟩|⟨i,j,_,_,rfl⟩
  · exact nat_inside _ _
  · exact in_pair (counts_limit _) (nat_inside _ _) (nat_inside _ _)
  · exact in_pair (counts_limit _) (nat_inside _ _) (nat_inside _ _)
  · exact in_pair (counts_limit _) (nat_inside _ _) (nat_inside _ _)
  exact in_pair (counts_limit _) (nat_inside _ _)
    (in_pair (counts_limit _) (nat_inside _ _) (nat_inside _ _))

theorem finite_restrict (k : Numerical W) (h : W.has s) (e : CompleteOn s d)
    (p : W.has d) (t : FiniteIn W s) : FiniteIn W d := by
  obtain ⟨i,v,u⟩ := t
  obtain ⟨_,a⟩ := e.resolve
  have l := a.mapOn (b:=lowerSet d)
    (fun _ h => (lower_iff _ _).mpr (a.read.mpr ⟨h,rfl⟩).bounds.2)
  exact ⟨_,v,u.trans (l.cover h p) (Scope.down k.omega v) h p⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem keys_finite (H : Gauge W K P G) (t : History.TrueArithmetic M)
    (n : M.N) (d' : ∀ k, mem k d → IsKey t n k) : FiniteIn W d := by
  obtain ⟨g,h,q⟩ := term_table (H:=H) (L:=fun _ _ => True)
    (f:=fun _ => keyAt D) (Active.one H.numbers.zero)
    (Ground.top H _) (cert_keyAt t (Datum.snd _ _).digit)
  obtain ⟨r,z,k⟩ := key_cover D t n
  refine ⟨r,z,g,h,?_,?_⟩
  · intro x m
    obtain ⟨i,v,rfl⟩ := k x (d' x m)
    exact ⟨_,v,q.entry (i:=i) trivial⟩
  intro i y x _ w _ l e
  obtain ⟨n,rfl⟩ := (numbers _).mp ((ordinal_ord _).1 _ z _ y)
  exact ((q.read (nat_inj D)).mp l).2.symm.trans ((q.read (nat_inj D)).mp e).2

theorem keys_inside (H : Gauge W K P G) (t : History.TrueArithmetic M) (n : M.N)
    (d' : ∀ k, mem k d → IsKey t n k) (w : W.has d)
    (h : W.has (ordinal S)) (l : Limit S) (o : counts D < S) : Inside S d :=
  finite_in_stage H.numbers h l o w (fun _ m => (mem_level _ _).mpr ((d' _ m).small.up o.1))
    (keys_finite H t n d')

#print axioms keys_inside
end GapStudy.ThreeSort.Local.Obj.Lab
