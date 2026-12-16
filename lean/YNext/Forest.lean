import IBLPShift.Starts
import IBLPShift.Plain

/-! Closed paths in the forest of penultimate points.  Edges remember
the actual physical addresses rather than just their linear order. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t a b c d x y z u v : ℕ}

inductive Under (X : Diagram) (x : ℕ) : ℕ → Prop
  | refl : Under X x x
  | step {y z : ℕ} : Under X x y → Qedge X y z → Under X x z

namespace Under
theorem one (g : Qedge X x y) : Under X x y := .step .refl g

theorem le (h : Under X x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | step _ e ih => exact ih.trans e.lt.le

theorem trans (g : Under X x y) (h : Under X y z) : Under X x z := by
  induction h with
  | refl => exact g
  | step _ e ih => exact ih.step e

theorem pop (h : Under X x z) (e : Qedge X y z) (l : x < z) : Under X x y := by
  cases h with
  | refl => exact (Nat.lt_irrefl _ l).elim
  | step h v => exact (v.father.symm.trans e.father) ▸ h

theorem left (h : Under X x z) (v : Under X y z) (l : x ≤ y) : Under X x y := by
  induction v with
  | refl => exact h
  | step t e ih =>
    have := t.le
    rcases h.le.eq_or_lt with eq|lt
    · have := e.lt;omega
    exact ih (h.pop e lt)

theorem fork (h : Under X x z) (v : Under X y z) : Under X x y ∨ Under X y x :=
  (le_total x y).imp (h.left v) (v.left h)

theorem change (h : Under X x y) (e : ∀ v, 0<v → v ≤ y → line Y v=line X v)
    (b : y ≤ Y.length) : Under Y x y := by
  induction h with
  | refl => exact .refl
  | @step y z _ a ih =>
    have p := a.lt
    exact .step (ih (fun _ t l => e _ t (l.trans p.le)) (p.le.trans b))
      ⟨p,b,by rw [e _ (by omega) le_rfl,a.father]⟩

theorem trim (h : Under X x y) (e : Y <+: X) (b : y ≤ Y.length) : Under Y x y :=
  h.change (fun _ l p => (lineInitial e (p.trans b) l).symm) b

theorem extend (h : Under X x y) (e : X <+: Y) : Under Y x y := by
  induction h with
  | refl => exact .refl
  | step _ a ih => exact .step ih (a.lift e)

theorem last (h : Under X x y) (lt : x<y) :
    ∃ z, Under X x z ∧ Qedge X z y := by
  cases h with
  | refl => exact (Nat.lt_irrefl _ lt).elim
  | step h a => exact ⟨_,h,a⟩

theorem acts {f : ℕ → ℕ} (h : Under X x y)
    (act : ∀ j k, x ≤ j → k ≤ y → Qedge X j k → Under Y (f j) (f k)) :
    Under Y (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | step h e ih =>
    exact (ih (fun _ _ l r => act _ _ l (r.trans e.lt.le))).trans (act _ _ h.le le_rfl e)
end Under

def Planar (X : Diagram) :=
  ∀ {i j k : ℕ}, Under X i k → i ≤ j → j ≤ k → Under X i j

structure Track (X : Diagram) (f : ℕ → ℕ) (n : ℕ) : Prop where
  edge : ∀ i, i<n → Qedge X (f i) (f (i+1))

namespace Track
variable {f g : ℕ → ℕ}

theorem between (a : Track X f n) (h : i ≤ j) (b : j ≤ n) : Under X (f i) (f j) := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact .step (ih (by omega)) (a.edge _ (by omega))

theorem strict (a : Track X f n) (h : i < j) (b : j ≤ n) : f i < f j :=
  (a.edge i (h.trans_le b)).lt.trans_le (a.between h b).le

theorem equal (a : Track X f n) (p : i ≤ n) (q : j ≤ n)
    (e : f i=f j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact ((a.strict l q).ne e).elim
  · exact l
  exact ((a.strict l p).ne e.symm).elim

theorem slice (a : Track X f n) (b : i ≤ n) : Track X f i :=
  ⟨fun _ h => a.edge _ (h.trans_le b)⟩

theorem index (a : Track X f n) (h : Under X x (f n)) (b : f 0 ≤ x) :
    ∃ i, i ≤ n ∧ f i = x := by
  induction n with
  | zero => exact ⟨0,le_rfl,Nat.le_antisymm b h.le⟩
  | succ n ih =>
    rcases h.le.eq_or_lt with e|l
    · exact ⟨_,le_rfl,e.symm⟩
    obtain ⟨i,t,r⟩ := ih (a.slice (Nat.le_succ n)) (h.pop (a.edge n (by omega)) l)
    exact ⟨i,t.trans (Nat.le_succ _),r⟩

theorem align (a : Track X f n) (b : Track X g m) (e : f n = g m)
    (li : i ≤ n) (lj : j ≤ m) (d : n-i=m-j) : f i=g j := by
  induction n generalizing m with
  | zero =>
    have u : i=0 := by omega
    have v : j=m := by omega
    rw [u,v,e]
  | succ n ih =>
    by_cases q : i=n+1
    · rw [q,show j=m by omega,e]
    obtain ⟨k,rfl⟩ : ∃ k, m=k+1 := ⟨m-1,by omega⟩
    have h := (a.edge n (by omega)).father
    rw [e,(b.edge k (by omega)).father] at h
    exact ih (a.slice (by omega)) (b.slice (Nat.le_succ k)) h.symm (by omega)
      (by omega) (by omega)

theorem same_index (a : Track X f n) (b : Track X g m) (start : f 0=g 0)
    (stop : f n = g m) : n=m := by
  rcases lt_trichotomy n m with l|l|l
  · have e := a.align b stop (i:=0) (j:=m-n) (by omega) (by omega) (by omega)
    exact ((b.strict (by omega : 0<m-n) (by omega)).ne (start.symm.trans e)).elim
  · exact l
  have e := b.align a stop.symm (i:=0) (j:=n-m) (by omega) (by omega) (by omega)
  exact ((a.strict (by omega : 0<n-m) (by omega)).ne (start.trans e)).elim

theorem extend (a : Track X f n) (p : X <+: Y) : Track Y f n :=
  ⟨fun i l => (a.edge i l).lift p⟩
end Track
#print axioms Track.align
#print axioms Track.index
end YNext
