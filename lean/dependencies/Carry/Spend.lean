import Carry.Budget

/-! Maximize only the physical root on the given band. Each true
ancestor a has a reserve above it, usable if the requested logical
price is strictly larger than a. -/
namespace OneY.PairPTO.Window.Relax.Budget
open Neighbour (Near)
variable {r B b d n m c u k i x y a p l q j t w : ℕ} {D E : Scores} {M P : Price}

structure Paid (B d r c u k p q : ℕ) (D E : Scores) : Prop where
  pay : q<E k (S B c) (S B u)
  legal : Legal r E k q (S B c)
  pub : k=r → q=p
  zero : k<r → 0<p → d<q
  anc : k<r → ∀ ⦃a t⦄, a≤c → D k a c=a+1 → t≤1 → a+t<p → S B a+tile d t<q

def Cash (k r : ℕ) (E : Scores) (B c u q : ℕ) :=
  q<E k (S B c) (S B u) ∧ Legal r E k q (S B c)

theorem Track.dummy (h : Track B b r n D E) (cu : c<u) (un : u<n) (kr : k<r)
    (pay : p<D k c u) : Cash k r E B c u b := by
  have y := (h.bands kr).pin (cu.trans un) h.bal
  have low := h.bal.trans (below B c).le
  have q := h.tgt.1 kr.le low (SL.mpr (cu.trans un))
  exact ⟨(h.bands kr).pos cu.le un (by omega),.inr ⟨low,by omega⟩⟩

theorem Track.credit (h : Track B b r n D E) (cu : c<u) (un : u<n) (kr : k<r)
    (ac : a≤c) (e : D k a c=a+1) (t1 : t≤1) (pay : a+t<D k c u) :
    Cash k r E B c u (S B a+tile b t) := by
  have c1 := h.src.1 kr.le cu.le un
  have low : S B a+tile b t≤S B c := fits h.bal (by omega)
  have y := (h.bands kr).pair ac (cu.trans un) e (tile_le h.bal t) low
  have q := h.tgt.1 kr.le low (SL.mpr (cu.trans un))
  exact ⟨(h.bands kr).read ac cu.le un e t1 pay,.inr ⟨low,by omega⟩⟩

theorem Track.pay (h : Track B b r n D E) (cu : c<u) (un : u<n) (kr : k≤r)
    (v : p<D k c u) (db : d≤b) (g : d<b ∨ Near r D k p c) :
    ∃ q, Paid B d r c u k p q D E := by
  rcases kr.eq_or_lt with e|e
  · subst k
    exact ⟨p,v.trans_le (h.last cu.le un),.inl rfl,fun _ => rfl,by omega,by omega⟩
  have z := h.dummy cu un e v
  obtain ⟨q,s,m⟩ := Priority.greatest (P:=Cash k r E B c u)
    ⟨_,z⟩ ⟨E k (S B c) (S B u),fun _ l => l.1.le⟩
  have base := m b z
  have bal := h.bal
  refine ⟨q,s.1,s.2,by omega,?_,?_⟩
  · intro _ hp
    rcases g with o|o
    · omega
    obtain ⟨x,t,xc,k0,t1,rfl⟩ := (o.resolve_left e.ne).resolve_left hp.ne'
    have w := m _ (h.credit cu un e xc k0 t1 v)
    have := below B x;omega
  intro _ a t ac a0 t1 tp
  have c1 := h.src.1 kr cu.le un
  have extra := m _ (h.credit cu un e ac a0 (t:=1) le_rfl (by omega))
  rw [tile,if_neg (by decide : ¬1=0)] at extra
  rcases g with o|o
  · unfold tile;split <;> omega
  obtain ⟨x,j,xc,k0,j1,rfl⟩ := (o.resolve_left e.ne).resolve_left (by omega)
  have w := m _ (h.credit cu un e xc k0 j1 v)
  by_cases l : a<x
  · have := room (db.trans bal) l t;omega
  have g0 : t=0 := by omega
  rw [g0,tile,if_pos rfl];omega

structure Parallel (B b d n c u l w : ℕ) (M P : Price) : Prop where
  db : d≤b
  bal : b≤B
  h : Follows B b n M P
  small : Price.Valid M n
  large : Price.Valid P (S B n)
  cu : c<u
  un : u<n
  cap : min l (c+1) ≤ M c u
  enough : 0<l → d<w
  higher : c<l → w=S B u
  gate : ∀ ⦃a t⦄, a≤c → M a c=a+1 → t≤1 → a+t<l → S B a+tile d t<w

theorem Track.line (h : Track B b r n D E) (cu : c<u) (un : u<n) (kr : k≤r)
    (v : p<D k c u) (db : d≤b) (f : Paid B d r c u k p q D E) (ir : i<r) :
    Parallel B b d n c u (Prices.cap k p u i) (Prices.cap k q (S B u) i) (D i) (E i) := by
  have b0 := h.bal
  have big := below B u
  have := h.src.1 kr cu.le un
  refine ⟨db,b0,h.bands ir,h.src.2.1 ir,h.tgt.2.1 ir,cu,un,h.src.limit cu un kr v i,?_,?_,?_⟩
  · unfold Prices.cap
    split
    · omega
    split
    · next g => exact f.zero (by omega)
    omega
  · unfold Prices.cap;split_ifs <;> omega
  intro a t ac anc t1 lt
  unfold Prices.cap at *
  split_ifs at *
  · exact room (db.trans b0) (ac.trans_lt cu) t
  · next g =>
      have e : i=k := by omega
      subst i;exact f.anc ir ac anc t1 lt
  omega

#print axioms Track.pay
#print axioms Track.line
end OneY.PairPTO.Window.Relax.Budget
