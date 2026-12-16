import YNext.Ledger

/-! Two kinds of reallocation are needed. A full pair can lower its
last counter without changing owner. Either full or lowered pairs can
release the entire old segment, preserving every earlier fee. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
open IBLP IBLP.WF030.Board IBLP.WF030.Block
variable {s t : Board} {k₀ : Block} {g h : Graph}

variable {L K V : ℕ→Tag r}


def Credit (D : Cluster r 4) (k : ℕ) (A : Role r) :=
  match A with
  | none => D.bank (Role.fee k none 2)
  | some a => Lease (Role.fee k (some a) 1) a.body D

def ready (a : Tag r) := Credit a.owner a.band a.role

def Prior (S : Finset (Name r 4)) (D : Cluster r 4) := ∀ x∈S, x<D.low

namespace Credit

theorem blue (k : ℕ) (a : Credit D k none) (e : Prior S D) :
    ∃ C, Lease (Role.fee k none 1) C D ∧ Prior S C := by
  let v : Fee r 4 := Role.fee k none 1
  have z : D.low.free := Cost.left a
  have u : v.Before (Role.fee k none 2) := Role.within _ _ (by decide : (1:Fin 4)<2)
  have l : v.root<D.low := Name.focus z _
  obtain ⟨t,b,c,f⟩ := funded a u l e 4
  let C : Cluster r 4 := ⟨fun i => t i.val,fun {i j} q =>
    (f _ _ (show i.val<j.val from q) (by have:=j.isLt;omega)).lt⟩
  have tail : Cost v C.high D.low := by rw [←b];exact f 3 4 (by decide) le_rfl
  have inside : C.bank v := f 0 3 (by decide) (by decide)
  exact ⟨C,⟨tail.lt,tail.follow (Cost.cheaper a u l.le),
    ⟨v,.inr rfl,.inr (show (Name.pin r (1:Fin 4)).anchor from (1:Fin 4).isLt),inside⟩⟩,
    c 0 (by decide)⟩

theorem horizontal (k : ℕ) (a : Credit D k none) (e : Prior S D) :
    ∃ b : Strip r, Credit D k (some b) ∧ b.high<D.low ∧ ∀ x∈S, x<b.lead := by
  obtain ⟨t,b,c,f⟩ := Strong.supply a e 5
  let U : Cluster r 4 := ⟨fun i => t (i.val+1),fun {i j} q =>
    (f _ _ (Nat.succ_lt_succ (show i.val<j.val from q)) (by have:=j.isLt;omega)).2.1⟩
  have top : Strong (k+1) U.high D.low := by rw [←b];exact f 4 5 (by decide) le_rfl
  have bot : Strong (k+1) U.low U.high := f 1 4 (by decide) (by decide)
  have w := f 0 1 (by decide) (by decide)
  let t₀ : Strip r := ⟨t 0,U,w.1,w.2.1⟩
  have j : Cluster.Loan k U D :=
    ⟨top.2.1,bot.to_cheap (Nat.lt_succ_self _) le_rfl,
      (top.trans (Strong.of_loan a)).to_cheap (Nat.lt_succ_self _) U.span.le⟩
  exact ⟨t₀,base_loan j,top.2.1,c 0 (by decide)⟩

theorem release (a : Credit D k A) (e : Prior S D)
    (m : ∀ t : Strip r, A=some t → Prior S t.body) :
    ∃ C, Lease (Role.fee k A 1) C D ∧ Prior S C := by
  cases A with
  | none => exact blue k a e
  | some t => exact ⟨_,a,m _ rfl⟩

theorem free (a : Credit D k A) : D.low.free := by
  cases A with
  | none => exact Cost.left a
  | some t => exact Lease.fresh a

theorem at_start (r k : ℕ) (e : k+1≤r) : ∃ D : Cluster r 4, Credit D k none := by
  obtain ⟨f,a,_⟩ := Cluster.prepared (r:=r) (H:=4) 0
    (by decide : 2<3) (by decide)
  refine ⟨f 0,?_⟩
  have z := (a 0 le_rfl).bank
  rcases e.eq_or_lt with l|l
  · subst r;exact z
  exact Cost.cheaper z (.inl l) (Name.focus (Cost.left z) _).le
end Credit

#print axioms Credit.release
#print axioms Credit.horizontal
#print axioms Credit.at_start
end
end YNext.Rates
