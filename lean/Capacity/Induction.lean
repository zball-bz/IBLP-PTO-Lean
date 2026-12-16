import Capacity.Numerical

/-! A bounded amount of space for an arbitrarily long finite batch.
The groups are indexed in reverse physical order. Consecutive groups
need not be joined by an ordinary horizontal arrow. -/
namespace GapStudy.Refutation.Ledger
open Scale OneY.PairPTO.ACA
variable {C : Scale} (L : Ledger C) {x y : C.Seq} {w : C.G.W}

def Step (X : L.R.D w) : Prop :=
  ∀ i, L.lower.has (w:=w) i X → ∃ u, ∃ g : C.G.Hom w u,
    L.lower.has (w:=u) (i+1) (L.R.map g X)

theorem uniform_step (X : C.Stream L.R x)
    (h : ∀ ⦃y⦄ (f : C.Arrow x y) (a : ℕ → ℕ),
      L.lower.read.app a (C.along L.R f X) →
      L.lower.read.app (fun i => a i+1) (C.along L.R f X)) :
    ∃ b, ∀ i, b ≤ i → ∀ ⦃u⦄ (f : C.G.Hom (x.atN i) u), b ≤ C.pay u → L.Step (L.R.map f (X i)) := by
  apply C.uniformly (x:=x) (fun {i _} f => L.Step (L.R.map f (X i)))
  intro y f e
  have t (i) : ∃ n, L.lower.has (w:=y.atN i) n (C.along L.R f X i) ∧
      ∀ ⦃u⦄ (g : C.G.Hom (y.atN i) u), ¬ L.lower.has (w:=u) (n+1)
        (L.R.map g (C.along L.R f X i)) := by
    by_contra b
    apply e i
    intro n z
    by_contra j
    exact b ⟨n,z,fun u g k => j ⟨u,g,k⟩⟩
  choose a d m using t
  obtain ⟨z,g,u⟩ := L.lower.reveal (h f a (L.lower.of_seen d))
  exact m (g.ix 0) (g.app 0) (u 0)

/-- A fresh copy of the saved group has the same capacity even if
the caller has exhausted its own. Only one real and one numerical
positive fact need to be handed back. -/
def Batch : Prop :=
  ∀ s, ∃ d, ∀ ⦃w⦄ (X : L.R.D w), d ≤ C.pay w → ∀ m : ℕ,
    ∃ v : ℕ → C.G.W, ∃ f : ∀ i, C.G.Hom w (v i), (∀ i, i ≤ m → s ≤ C.pay (v i)) ∧
      ∀ i, i<m → ∀ ⦃u⦄ (g : C.G.Hom (v i) u),
        L.lower.has (w:=u) (i+1) (L.R.map g (L.R.map (f i) X)) →
        ∃ z, ∃ k : C.G.Hom (v (i+1)) z, s ≤ C.pay z ∧
          L.lower.has (w:=z) (i+1) (L.R.map k (L.R.map (f (i+1)) X))

theorem through (t : L.Batch) (s : ℕ) :
    ∃ d, ∀ ⦃w⦄ (X : L.R.D w), d ≤ C.pay w → L.lower.has (w:=w) 0 X →
    (∀ ⦃v⦄ (f : C.G.Hom w v), s ≤ C.pay v → L.Step (L.R.map f X)) →
    ∀ m : ℕ, ∃ u, ∃ g : C.G.Hom w u, s ≤ C.pay u ∧ L.lower.has (w:=u) m (L.R.map g X) := by
  obtain ⟨d,a⟩ := t s
  refine ⟨d,?_⟩
  intro w X b p h m
  obtain ⟨v,f,l,r⟩ := a X b m
  have j (i) (e : i ≤ m) : ∃ z, ∃ k : C.G.Hom (v i) z, s ≤ C.pay z ∧
      L.lower.has (w:=z) i (L.R.map k (L.R.map (f i) X)) := by
    induction i with
    | zero =>
      exact ⟨_,C.G.unit _,l 0 e,L.lower.keep _ (L.lower.keep _ p)⟩
    | succ i ih =>
      obtain ⟨u,g,d,c⟩ := ih (by omega)
      have q := h (C.G.comp (f i) g) d
      rw [Fibre.two] at q
      obtain ⟨z,k,A⟩ := q i c
      exact r i e (C.G.comp g k) (by rwa [Fibre.two])
  obtain ⟨u,g,b,c⟩ := j m le_rfl
  exact ⟨u,C.G.comp (f m) g,b,by rwa [Fibre.two]⟩

theorem induction_of_seen (t : L.Batch) (X : C.Stream L.R x)
    (b : L.lower.seen (fun _ => 0) X)
    (h : ∀ ⦃y⦄ (f : C.Arrow x y) (a : ℕ → ℕ),
      L.lower.read.app a (C.along L.R f X) →
      L.lower.read.app (fun i => a i+1) (C.along L.R f X))
    (a : ℕ → ℕ) : L.lower.read.app a X := by
  obtain ⟨s,e⟩ := L.uniform_step X h
  intro y f
  obtain ⟨z,g,r⟩ := C.build (x:=y) (fun {i _} g =>
    L.lower.has (w:=_) (a (f.ix i)) (L.R.map g (C.along L.R f X i))) (by
    intro n
    let m := max s n
    obtain ⟨d,q⟩ := L.through t m
    let i := max d m
    have l : s ≤ f.ix i := (show s ≤ i by unfold i m;omega).trans (f.le _)
    have h' : ∀ ⦃v⦄ (j : C.G.Hom (y.atN i) v), m ≤ C.pay v →
        L.Step (L.R.map j (C.along L.R f X i)) := by
      intro v j c
      have H := e _ l (C.G.comp (f.app i) j) ((Nat.le_max_left _ _).trans c)
      rwa [Fibre.two] at H
    obtain ⟨u,j,c,P⟩ := q (C.along L.R f X i)
      ((Nat.le_max_left _ _).trans (y.enough i)) (L.lower.push b f i) h' (a (f.ix i))
    exact ⟨i,by unfold i m;omega,u,(Nat.le_max_right _ _).trans c,j,P⟩)
  refine ⟨z,g,?_⟩
  rw [along_comp,along_comp]
  exact r

theorem induction (t : L.Batch) : L.view.Induction := by
  intro x X b h a
  have z : L.lower.read.app (w:=x) (fun _ => 0) X := by
    have k := b (unit x) (fun _ => 0)
      ⟨0,fun _ _ => (Raw.standardModel.zero_graph _ _).mpr rfl⟩
    rw [Fibre.one] at k
    exact k
  apply L.lower.read.reg
  intro y f
  obtain ⟨u,g,c⟩ := z f
  refine ⟨u,g,L.induction_of_seen t _ c ?_ _⟩
  intro v j n p
  rw [← along_comp] at p ⊢
  exact h _ n (fun i => n i + 1) ⟨0,fun _ _ => (Raw.standardModel.succ_graph _ _).mpr rfl⟩ p

#print axioms through
#print axioms induction
end GapStudy.Refutation.Ledger
