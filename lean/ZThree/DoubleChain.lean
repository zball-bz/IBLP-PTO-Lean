import ZThree.DoubleRequirements

/-! Only the order of the finitely many rational labels in a
finite subsystem matters. The rank counts all recorded labels below
a queried one, allowing ties at unrecorded labels. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}

namespace Request
def source : Request r → ℚ
  | .has i | .inside i .. | .accurate i .. | .output i .. => i

def index : List (Request r) → ℚ → ℕ
  | [], _ => 0
  | a::l, i => if a.source < i then index l i + 1 else index l i

theorem index_mono (l : List (Request r)) : Monotone (index l) := by
  intro i j h
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [index,index]
    split
    · next k => rw [if_pos (k.trans_le h)];omega
    split <;> omega

theorem index_strict {l : List (Request r)} {a : Request r} (b : a ∈ l)
    {i : ℚ} (h : a.source < i) : index l a.source < index l i := by
  induction l with
  | nil => cases b
  | cons u l ih =>
    rw [index,index]
    rcases List.mem_cons.mp b with rfl|e
    · rw [if_neg (lt_irrefl _),if_pos h]
      exact Nat.lt_succ_of_le (index_mono _ h.le)
    have := ih e
    split
    · next m => rw [if_pos (m.trans h)];omega
    split <;> omega
end Request

namespace Frame
variable (A : Frame W)

noncomputable def base := Obj.union (dbl (omegaObj D) A.set)

theorem has_base : W.has A.base := Scope.union (Scope.dbl A.nums.omega A.power.1)

theorem holds_base (h : Sub A.base t) : A.HoldsBase t :=
  ⟨fun _ m => h _ ((mem_union _ _).mpr ⟨_,(mem_dbl _ _ _).mpr (.inl rfl),m⟩),
   fun _ m => h _ ((mem_union _ _).mpr ⟨_,(mem_dbl _ _ _).mpr (.inr rfl),m⟩)⟩

theorem secondary (h : A.HoldsBase t) : ∃ z, A.region t z :=
  ⟨⟨_,A.nums.zero,fun x m => (nat_zero x m).elim⟩,h.1 _ (nat_mem D D.B.zero)⟩

theorem satisfies (w : Prepared W (r+1) K) (l : List (Request (r+1))) :
    ∃ S : ℚ → A.view.F → Prop, ∀ a ∈ l, a.satisfied A.view S := by
  obtain ⟨f,ok,inc⟩ := (A.combined w l).sequence w A.has_base
  let u := fun i => level (f (Request.index l i))
  have m (i) : A.HoldsBase (u i) := A.holds_base (ok _).2.2.1
  have up {i j : ℚ} (h : i≤j) : Sub (u i) (u j) := by
    rcases (Request.index_mono l h).eq_or_lt with eq|h
    · unfold u;rw [eq];exact Sub.refl _
    exact fun _ k => (mem_level _ _).mpr (((mem_level _ _).mp k).up (inc _ _ h).1)
  refine ⟨fun i => A.region (u i),?_⟩
  intro a d
  have req (i : ℚ) : A.req a (u i) := (ok _).2.2.2 _ d
  cases a with
  | has i => exact A.secondary (m i)
  | inside i j h => exact fun _ v => up h _ v
  | accurate i p b => exact req i (m i)
  | output i j h k p =>
    have y : Request.index l i < Request.index l j := Request.index_strict d h
    exact req j (m j) _ ((mem_level _ _).mpr (level_lower (inc _ _ y))) (up h.le)

end Frame
#print axioms Frame.satisfies
end GapStudy.ThreeSort.Double
