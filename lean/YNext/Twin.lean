import YNext.Quiet

/-! Inserting two positions in front of an otherwise uniform short
column. The first column has lower height zero, the second has height
one. Their upper ports retain all old vertical arrows. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {i j l m n t x y z : ℕ}


structure Twin (X : Diagram) (f g : ℕ → ℕ) (n : ℕ) : Prop where
  valid : Path D X
  front : Track X f (n+6)
  side : Track X g (n+7)
  sep : f (n+6)<g 0
  tail : g (n+7)=X.length
  first : Vertical X f g 1
  blue : Vertical X f g 2
  guard : ∀ i, 3≤ i → i≤5 → (line X (g i)).pivot=f 3
  high : ∀ t, t≤n+1 → Vertical X f (g ∘ skip 0 1) (4+t)

namespace Blue
def cut (X : Diagram) := Block.mk X 1
def next (X : Diagram) (g : ℕ → ℕ) (i : ℕ) :=
  if i<4 then g i else (cut X).φ (g (i-2))

variable (d : Blue X f g (n+5))
local notation "K" => cut X
local notation "W" => out (cut X)
local notation "G₁" => next X g
include d

theorem step : AtBlock K := d.run.atBlock 1
theorem pivot : (K).P=g 3 := d.run.pivot
theorem start : (K).A=g 2 := by
  change (active X).minPt=g 2
  rw [d.run.row];rfl
theorem left (b : i≤n+6) : f i<g 2 :=
  (d.front.le b le_rfl).trans_lt (d.sep.trans_le (d.side.le (by decide) (by omega)))
theorem shade : Stretch K f f 1 0 (n+6) :=
  Exact.fixed_track d.step d.front (by rw [d.start];exact d.left le_rfl)
theorem low (b : i≤n+6) : (K).φ (f i)=f i := d.step.old _ (by rw [d.start];exact d.left b)

theorem value (p : 0< i) (b : i≤n+5) :
    G₁ (skip 0 1 i)=(K).φ (g i) := by
  rcases Nat.eq_or_lt_of_le p with rfl|l
  · change g 1=(K).φ (g 1)
    exact (d.step.old _ (by rw [d.start];exact d.side.strict (by decide) (by omega))).symm
  have e : skip 0 1 i=i+2 := lift_high l
  rw [e,next,if_neg (by omega),Nat.add_sub_cancel]

theorem kept (b : i≤n+5) :
    G₁ (skip 0 1 i)=(K).φ (g i) := by
  rcases Nat.eq_zero_or_pos i with rfl|p
  · change g 0=(K).φ (g 0)
    exact (d.step.old _ (by rw [d.start];exact d.side.strict (by decide) (by omega))).symm
  exact d.value p b

theorem range (l : 3≤ i) (b : i≤n+5) :
    (K).P≤g i ∧ g i<(K).X.length :=
  ⟨by rw [d.pivot];exact d.side.le l b,(d.side.le b le_rfl).trans_lt d.tail⟩

theorem push (l : 3≤ i) (b : i≤n+5) :
    Vertical W f (G₁ ∘ skip 0 1) i := by
  have a : Aligned K g (G₁ ∘ skip 0 1) 1 0 i := by
    intro j h t r
    rw [more_nil] at r
    rw [show t=0 by omega,Nat.add_zero,Nat.add_zero,lift_nil,Function.comp_apply,
      d.kept (h.trans b)]
  have y := d.range l b
  have q := Vertical.grow (d.face i (by omega) b) d.step y.1 y.2
    (d.shade.slice (by omega)) a (Nat.zero_le _)
  rwa [lift_nil,Nat.add_zero] at q

theorem rate (l : 3≤ i) (b : i≤n+5) :
    Qedge W ((K).φ (g (i-1))) ((K).φ (g i)) := by
  have q := d.range l b
  have v : Vertical (K).X f g i := d.face i (by omega) b
  have e : Qedge (K).X (g (i-1)) (g i) := by
    have y := d.side.edge (i-1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at y
  have t : width K (g i)=0 :=
    Exact.rate d.step q.1 q.2 (.inr (.inl (by rw [d.start,Block.row];exact v.pivot ▸ d.left (by omega))))
  have g := (Exact.same_iff d.step q.1 q.2).mp t
  rw [Block.row,e.father] at g
  exact g

theorem chain : Track W G₁ (n+7) := by
  constructor
  intro i l
  rcases lt_trichotomy i 3 with m|rfl|m
  · rw [next,next,if_pos (by omega),if_pos (by omega)]
    have e := d.side.edge i (by omega)
    exact (e.initial (List.dropLast_prefix _) (by
      rw [List.length_dropLast]
      have := (d.side.le (i:=i+1) (by omega) le_rfl).trans_lt d.tail
      omega)).lift d.step.retained
  · change Qedge (expand X 2) (g 3) (site X 2 (g 2))
    rw [d.run.before 1]
    exact d.run.run (by decide : 0<2)
  rw [next,next,if_neg (by omega),if_neg (by omega)]
  have q := d.rate (i:=i+1-2) (by omega) (by omega)
  rwa [show i+1-2-1=i-2 by omega] at q

theorem old (p : 0< i) (b : i≤3) : Vertical W f G₁ i := by
  have w := d.face i p (by omega)
  have z := d.side.pos p (by omega)
  have u := (d.side.le (i:=i) (by omega) le_rfl).trans_lt d.tail
  have t : Vertical W f g i :=
    w.change (d.step.out_low (v:=g i) z u)
  exact Vertical.congr t (fun _ _ => rfl) (fun _ h => if_pos (by omega))

theorem pivot4 : (line W (G₁ 4)).pivot=f 3 := by
  change (line (expand X 2) (site X 2 (g 2))).pivot=f 3
  rw [d.run.before 1]
  let k := Block.mk X 0
  have h : AtBlock k := d.run.atBlock 0
  have q : k.P=g 3 := d.run.pivot
  have b : g 3<X.length := (d.side.le (by omega) le_rfl).trans_lt d.tail
  have a : k.A=g 2 := by change (active X).minPt=g 2;rw [d.run.row];rfl
  change (line W (k.φ (g 3))).pivot=f 3
  have sub : out k <+: W := Exact.prior d.step
  rw [lineInitial sub (h.in_φ q.le b) (h.pos_φ q.le),Exact.forward_pivot h q.le b]
  have z : (k.row (g 3)).pivot=f 3 := (d.face 3 (by decide) (by omega)).pivot
  rw [z,h.old _ (by rw [a];exact d.left (by omega))]

theorem twin : ∃ Y, Path X Y ∧ Twin Y f G₁ n := by
  let z := G₁ (n+7)
  let Y := (W).take z
  have sub : Y <+: W := List.take_prefix _ _
  have bound : z≤(W).length := by
    have h := (d.chain.edge (n+6) (by omega)).bound
    exact h
  have e : Y.length=G₁ (n+7) := by unfold Y;rw [List.length_take,min_eq_left bound]
  have r : Path X Y := d.step.reaches.trans (Path.ofPrefix sub)
  have a : Path D Y := d.run.std.trans r
  have order : f (n+6)<G₁ 0 := d.sep
  have v := d.chain.trim sub e.ge
  have fr : Track W f (n+6) := by simpa only [lift_nil] using d.shade.data
  have fr' := fr.trim sub (order.le.trans ((v.le (Nat.zero_le _) le_rfl).trans e.ge))
  have keep (i) (p : 0< i) (u : i≤n+7) : line Y (G₁ i)=line W (G₁ i) :=
    (lineInitial sub ((v.le u le_rfl).trans e.ge) (v.pos p u)).symm
  refine ⟨Y,r,a,fr',v,order,e.symm,
    (d.old (by decide : 0<1) (by decide)).change (keep 1 (by decide) (by omega)),
    (d.old (by decide : 0<2) (by decide)).change (keep 2 (by decide) (by omega)),?_,?_⟩
  · intro j lo hi
    rw [keep j (by omega) (by omega)]
    rcases (show j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl
    · exact (d.old (by decide : 0<3) le_rfl).pivot
    · exact d.pivot4
    exact (d.push (i:=3) le_rfl (by omega)).pivot
  intro j lo
  apply Vertical.change (d.push (i:=4+j) (by omega) (by omega))
  rw [Function.comp_apply,skip,lift_high (by unfold B;omega)]
  exact keep _ (by omega) (by omega)

end Blue

theorem twin_start (n : ℕ) :
    ∃ X f g, Path (op (op IBLP.B 2) (n+4)) X ∧ Twin X f g n := by
  have d : First (op (op IBLP.B 2) (n+4)) Start.left (Start.right (n+2)) (n+5) :=
    Start.first (n+2)
  obtain ⟨Y,p,b⟩ := d.turn (by omega)
  obtain ⟨X,q,a⟩ := b.twin
  exact ⟨X,_,_,p.trans q,a⟩

#print axioms twin_start
end YNext.Band
