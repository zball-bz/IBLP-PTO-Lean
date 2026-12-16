import PanelA.Reach

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The physical address tests used by a trial. Its block contains
the diagram including its control, plus the number of prior copies. -/
def descends (A : World) (x b t : A.N) :=
  ∃ l n, nth A l 0=b ∧ nth A l n=t ∧
    ∀ i, i<n → nth A l (A.raw.S i)<nth A l i ∧
      pivot A (row A x (nth A l i))=nth A l (A.raw.S i)
def strand (A : World) (x a t b : A.N) :=
  a<t ∧ pivot A (row A x t)=a ∧ descends A x b t
def GoodStar (A : World) (k i : A.N) :=
  occurs A (change A k i) (marks A (ctrl A k)) ∧
  ∃ t, P A k≤t ∧ strand A (X A k) i t (change A k i)
def CanSend (A : World) (r i : A.N) :=
  minPt A r ≤ i → i<pivot A r → ∃ j, j<count A r ∧ nth A (pts A r) j=i
def initial (A : World) (x y : A.N) := take A y (size A x)=x

theorem descends_def {Γ : Context} {x b t : Value Γ} (h0 : Term Γ x) (h1 : Term Γ b) (h2 : Term Γ t) :
    Def Γ (fun A w => descends A (x A w) (b A w) (t A w)) := by
  unfold descends
  route_form

theorem strand_def {Γ : Context} {x a t b : Value Γ} (h0 : Term Γ x) (h1 : Term Γ a) (h2 : Term Γ t) (h3 : Term Γ b) :
    Def Γ (fun A w => strand A (x A w) (a A w) (t A w) (b A w)) := by
  unfold strand
  route_form

theorem GoodStar_def {Γ : Context} {k i : Value Γ} (h0 : Term Γ k) (h1 : Term Γ i) :
    Def Γ (fun A w => GoodStar A (k A w) (i A w)) := by
  unfold GoodStar
  route_form

theorem CanSend_def {Γ : Context} {r i : Value Γ} (h0 : Term Γ r) (h1 : Term Γ i) :
    Def Γ (fun A w => CanSend A (r A w) (i A w)) := by
  unfold CanSend
  route_form

theorem initial_def {Γ : Context} {x y : Value Γ} (h0 : Term Γ x) (h1 : Term Γ y) :
    Def Γ (fun A w => initial A (x A w) (y A w)) := by
  unfold initial
  route_form

structure Gate (A : World) (k s : A.N) : Prop where
  realize : Reach A (X A k)
  pos : 0<P A k
  sub : initial A (raw A s) (drop A (X A k))
  cut : on A s (P A k)
  domain : ∀ i, on A s i → CanSend A (ctrl A k) i
  first : on A s (base A k)
  shut : ∀ i, on A s i → base A k < i → i≤P A k → ¬start A s i
  marked : ∀ i, on A s i → base A k ≤ i → i<P A k → hot A s i → GoodStar A k i

theorem Gate_iff {A : World} {k s : A.N} : Gate A k s ↔
    (Reach A (X A k)) ∧
    (0<P A k) ∧
    (initial A (raw A s) (drop A (X A k))) ∧
    (on A s (P A k)) ∧
    (∀ i, on A s i → CanSend A (ctrl A k) i) ∧
    (on A s (base A k)) ∧
    (∀ i, on A s i → base A k < i → i≤P A k → ¬start A s i) ∧
    (∀ i, on A s i → base A k ≤ i → i<P A k → hot A s i → GoodStar A k i) := by
  constructor
  · intro t;exact ⟨t.realize,t.pos,t.sub,t.cut,t.domain,t.first,t.shut,t.marked⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩

theorem Gate_def {Γ : Context} {k s : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) :
    Def Γ (fun A w => Gate A (k A w) (s A w)) := by
  simp only [Gate_iff]
  route_form

#print axioms Gate_def

end
end GapStudy.ThreeSort.Local.Arith.Moves
