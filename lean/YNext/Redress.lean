import YNext.Restore

/-! Finite support for one relabelling. The financial data need only
preserve the order on the displayed cells and the fixed roots. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}


structure Chart (S : Finset (Name r 4)) (f : Name r 4→Name r 4) : Prop where
  strict : ∀ x∈S, ∀ y∈S, x<y → f x<f y
  pins : ∀ x, x.anchor → f x=x
  free : ∀ x∈S, x.free → (f x).free

theorem chart (a : Shift S D E p f) : Chart S f := ⟨a.strict,a.pins,a.free⟩

def cells (u : Tag r) : Finset (Name r 4) := u.owner.cells ∪ match u.role with
  | none => ∅
  | some v => insert v.lead v.body.cells

def In (u : Tag r) (S : Finset (Name r 4)) := cells u⊆S

structure SameStrip (S : Finset (Name r 4)) (f : Name r 4→Name r 4)
    (A B : Strip r) : Prop where
  mem : A.lead∈S
  eq : f A.lead=B.lead
  body : Moved S f A.body B.body

inductive SameRole (S : Finset (Name r 4)) (f : Name r 4→Name r 4) : Role r→Role r→Prop
  | same : SameRole S f none none
  | step {A B : Strip r} (p : SameStrip S f A B) : SameRole S f (some A) (some B)

structure Same (S : Finset (Name r 4)) (f : Name r 4→Name r 4) (u v : Tag r) : Prop where
  owner : Moved S f u.owner v.owner
  band : u.band=v.band
  role : SameRole S f u.role v.role
  real : u.real=v.real

namespace SameStrip
variable {U V W : Strip r}

theorem unique (u : SameStrip S f U V) (v : SameStrip S f U W) : V=W := by
  have e := u.eq.symm.trans v.eq
  have a := u.body.unique v.body
  cases V;cases W;congr

theorem fee (u : SameStrip S f U V) (i : Fin 4) : f (U.mark i)=V.mark i := by
  rw [Strip.mark,Strip.mark];split
  · exact u.eq
  exact u.body.eq _
end SameStrip

namespace SameRole

theorem unique (a : SameRole S f A B) (b : SameRole S f A F) : B=F := by
  cases a <;> cases b
  · rfl
  rename_i p _ q;rw [p.unique q]

theorem fee (a : SameRole S f A B) (g : Chart S f) (i : Fin 4) :
    (Role.fee k A i).map f=Role.fee k B i := by
  cases a with
  | same =>
    rw [Role.fee,Fee.map, g.pins _ (show (Name.pin r i).anchor from i.isLt)]
  | step u => rw [Role.fee,Role.fee,Fee.map,u.fee]

theorem before {G : Role r} (a : SameRole S f A B) (b : SameRole S f F G)
    (g : Chart S f) (v : Role.Before A F) : Role.Before B G := by
  cases a <;> cases b <;> try contradiction
  · exact True.intro
  rename_i A₀ B₀ p A₁ B₁ q
  change B₀.high < B₁.lead
  rw [←q.eq,Strip.high,←p.body.high]
  exact g.strict _ (p.body.mem _) _ q.mem v
end SameRole

namespace Chart
variable (g : Chart S f)
include g

theorem move (b : ∀ i, C.pos i∈S) : ∃ M, Moved S f C M := by
  let M : Cluster r 4 := ⟨f ∘ C.pos,fun {_ _} l => g.strict _ (b _) _ (b _) (C.strict l)⟩
  exact ⟨M,b,fun _ => rfl⟩

theorem relocate {u : Tag r} (m : In u S) : ∃ v, Same S f u v := by
  have a : ∀ i, u.owner.pos i∈S := fun i => m (Finset.mem_union_left _ (u.owner.contains i))
  obtain ⟨d,z⟩ := g.move a
  suffices v : ∃ B, SameRole S f u.role B by
    obtain ⟨B,t⟩ := v;exact ⟨⟨d,u.band,B,u.real⟩,z,rfl,t,rfl⟩
  unfold In cells at m
  cases e : u.role with
  | none => exact ⟨_,.same⟩
  | some A =>
    rw [e] at m
    have t : A.lead∈S := m (Finset.mem_union_right _ (Finset.mem_insert_self ..))
    have l : ∀ i, A.body.pos i∈S := fun i =>
      m (Finset.mem_union_right _ (Finset.mem_insert_of_mem (A.body.contains i)))
    obtain ⟨C,w⟩ := g.move l
    let b : Strip r := ⟨f A.lead,C,g.free _ t A.free,by
      rw [←w.low];exact g.strict _ t _ (l 0) A.split⟩
    exact ⟨some b,.step ⟨t,rfl,w⟩⟩
end Chart

#print axioms Chart.relocate
end
end YNext.Rates
