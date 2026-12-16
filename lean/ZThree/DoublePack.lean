import ZThree.DoubleAgree

/-! Compress a triple of assignments by interleaving just the
coordinates used by the formula. -/
namespace GapStudy.ThreeSort.Double
open Function Local Local.Obj Local.Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D} {K : Space D}
    {r n j : ℕ} {P Q : Obj D → Prop} {a b t x y : Obj D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y} {π : Y → X}

namespace Fields
def Present (t : Obj D) (s : Fields D) (n : ℕ) :=
  ∀ i, i<n → mem (s.n i) t ∧ mem (s.r i) t ∧ mem (s.f i) t

def flatten (s : Fields D) (n : ℕ) (a : Obj D) (i : ℕ) :=
  if i<3*n then
    if i%3=0 then s.n (i/3) else if i%3=1 then s.r (i/3) else s.f (i/3)
  else a

def spread (σ : ℕ → Obj D) : Fields D :=
  ⟨fun i => σ (3*i),fun i => σ (3*i+1),fun i => σ (3*i+2)⟩

omit [OrderedBasis D] in
theorem Present.bounded {s : Fields D} (e : Present t s n) (u : mem a t) (i : ℕ) :
    mem (flatten s n a i) t := by
  unfold flatten
  split
  · next h =>
    have g := e (i/3) (by omega)
    split
    · exact g.1
    split
    · exact g.2.1
    exact g.2.2
  exact u

omit [OrderedBasis D] in
theorem restore {σ : ℕ → Obj D} {s : Fields D}
    (e : ∀ i, i<3*n → σ i=flatten s n a i) : Agree (spread σ) s n := by
  intro i l
  simp only [spread,e _ (by omega : 3*i<3*n),e _ (by omega : 3*i+1<3*n),
    e _ (by omega : 3*i+2<3*n)]
  simp (disch:=omega) only [flatten,if_pos,if_neg,
    show 3*i/3=i by omega,show (3*i+1)/3=i by omega,show (3*i+2)/3=i by omega,and_self]

theorem pack (D : Basis M) [OrderedBasis D] (W : Scope D) (n : ℕ) :
    ∃ (X : Type) (τ : Input D X) (σ : X → Fields D), Packs τ ∧ Given W τ σ ∧
      ∀ t s, Present t s n → (∃ a, mem a t) →
        ∃ x, WithinSet t τ x ∧ Agree (σ x) s n := by
  obtain ⟨X,τ,σ,k,u,y⟩ := packed_assignments D (3*n)
  refine ⟨X,τ,spread ∘ σ,k,fun _ => ⟨u.marks W _,u.marks W _,u.marks W _⟩,?_⟩
  rintro t s e ⟨a,v⟩
  obtain ⟨x,h,p⟩ := y t _ (e.bounded v)
  exact ⟨x,h,restore p⟩

end Fields

namespace Frame
variable (A : Frame W)

def HoldsBase (t : Obj D) := Sub (omegaObj D) t ∧ Sub A.set t
theorem HoldsBase.some {A : Frame W} (g : A.HoldsBase t) : ∃ a, mem a t :=
  ⟨_,g.1 _ (nat_mem D D.B.zero)⟩

theorem code_inside (h : A.HoldsBase t) {ρ : Env A.view} (e : fixed (A.region t) ρ n) :
    Fields.Present t (A.code ρ) n :=
  fun i l => ⟨h.1 _ (nat_mem D _),h.2 _ (ρ.r i).property,e i l⟩

end Frame
#print axioms Fields.pack
end GapStudy.ThreeSort.Double
