import ReplayBlock.Rates

/-! Canonical reindexing data. Relative widths in a later segment
are read from the actual scanned block. The resulting address of a
marker depends only on that marker and the control. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Tower (Warp)
variable {m i j n s u v x y : ℕ} {a b : Warp} {f g : Fn} {k : Block} {A B : Page}

def sumSlots (f : Fn) : Fn
  | 0 => 0
  | i+1 => sumSlots f i+f i+1

def counts (f : Fn) : Warp :=
  ⟨sumSlots f,rfl,strictMono_nat_of_lt_succ fun i => by rw [sumSlots];omega⟩

theorem counts_at (f : Fn) (i : ℕ) : (counts f).inc i=f i := by
  have h := (counts f).step i
  change sumSlots f _=sumSlots f _+_+1 at h
  rw [sumSlots] at h
  omega

theorem counts_congr (e : ∀ x, x < i → f x=g x) : counts f i=counts g i := by
  change sumSlots f i = sumSlots g i
  induction i with
  | zero => rfl
  | succ j ih => rw [sumSlots,sumSlots,e _ (Nat.lt_succ_self _),ih (fun _ l => e _ (by omega))]

def extras (m : ℕ) (k : Block) (p : Page) (i : ℕ) :=
  YNext.width k (p.atN (wall m (i+1))) / width m
def rates (m : ℕ) (k : Block) (p : Page) := counts (extras m k p)

theorem rates_agree (h : ∀ x, x≤top m i → A.atN x=B.atN x) :
    Agree i (rates m k A) (rates m k B) := by
  intro j l
  apply counts_congr
  intro x e
  have t := (wall_mono (m:=m) (show x+1 ≤ i from e.trans_le l)).trans (wall_lt m i m).le
  unfold extras
  rw [h _ t]

theorem scaled_agree (e : Agree i a b) : Agree (top m i) (scaled m a) (scaled m b) :=
  fun _ h => e.span _ (h.trans (Nat.le_succ _))

theorem restore_agree (e : Agree n a b) (d : Agree n f g) (l : i≤a n) :
    a.restore f i=b.restore g i := by
  rcases l.eq_or_lt with rfl|l
  · exact (a.original _ _).trans ((d n le_rfl).trans (by rw [e _ le_rfl,b.original]))
  obtain ⟨j,u,p,t,rfl⟩ := a.locate l
  have y : a.inc j=b.inc j := by rw [Warp.inc,Warp.inc,e _ p,e _ p.le]
  rw [a.read t,e _ p.le,b.read (t.trans_eq y),d _ p.le]

theorem scaled_stop (h : i≤n) (a : Warp) (m : ℕ) :
    span m a i≤span m a n := (scaled m a).mon h

theorem inc_scaled (a : Warp) (m : ℕ) (h : i<n) : span m a i < span m a n :=
  (scaled m a).lt h

def afterPage (m : ℕ) (k : Block) (p : Page) :=
  let a := scaled m (rates m k p)
  page (out k) (a.restore (k.φ ∘ p.atN)) (a p.stop)

theorem after_stop (m : ℕ) (k : Block) (p : Page) :
    (afterPage m k p).stop=span m (rates m k p) p.stop := rfl

theorem after_at (m : ℕ) (k : Block) (p : Page) (i : ℕ) :
    (afterPage m k p).atN (span m (rates m k p) i)=k.φ (p.atN i) :=
  (scaled m (rates m k p)).original _ _

theorem after_gap (m : ℕ) (k : Block) (p : Page) (e : j≤(scaled m (rates m k p)).inc i) :
    (afterPage m k p).atN (span m (rates m k p) i+j)=k.φ (p.atN i)+j :=
  (scaled m (rates m k p)).read e

theorem after_agree (h : ∀ x, x≤top m i → A.atN x=B.atN x) (k : Block) :
    ∀ x, x≤top m (rates m k A i) →
      (afterPage m k A).atN x = (afterPage m k B).atN x ∧
      (afterPage m k A).row x = (afterPage m k B).row x := by
  intro x l
  have a := rates_agree (k:=k) h
  rw [←span_top] at l
  have e : Agree (top m i) (k.φ ∘ A.atN) (k.φ ∘ B.atN) := fun _ v => congrArg _ (h _ v)
  have t := restore_agree (scaled_agree a) e l
  exact ⟨t,congrArg (line (out k)) t⟩

#print axioms after_agree
end GapStudy.Station
