import YNext.Twin

/-! The copy number is arbitrary. Each pass contributes one full lower
level while keeping the upper capacity fixed. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {i j l m n t x y z : ℕ}

namespace Twin
variable (d : Twin X f g n)
local notation "K" => Block.mk X m
local notation "W" => expand X (m+1)
local notation "V" => expand X m

def col (X : Diagram) (g : ℕ → ℕ) (b : ℕ) :=
  insert 2 (2*b) (site X b ∘ g)
def stop (n i : ℕ) := H (i+1)+n

theorem stop_eq (n i : ℕ) : stop n i=n+6+2*i := by unfold stop H B;omega

theorem mark (m i : ℕ) : col X g m (liftAt 2 (2*m) i)=site X m (g i) :=
  insert_base (by decide : 0<2) _ _ _

theorem at_zero (X : Diagram) (g : ℕ → ℕ) (i : ℕ) : col X g 0 i=g i := by
  rw [col,Nat.mul_zero,insert_nil];rfl

theorem mark_last (m n : ℕ) : col X g m (stop n m)=site X m (g (n+6)) := by
  rw [stop_eq,←lift_high (by omega : 2≤n+6),mark]

include d

theorem work : Face (active X) f (g ∘ skip 0 1) (n+5) := by
  have w := d.high (n+1) le_rfl
  unfold Vertical at w
  have e : (g ∘ skip 0 1) (4+(n+1))=X.length := by
    rw [Function.comp_apply,skip,lift_high (by unfold B;omega)]
    exact (congrArg g (by omega)).trans d.tail
  rw [e,activeLine,show 4+(n+1)=n+5 by omega] at w
  exact w

theorem positive : 0<(active X).pivot := by
  rw [d.work.pivot];exact d.front.pos (by omega) (by omega)

theorem stage (m : ℕ) : AtBlock (Block.mk X m) := AtBlock.all d.valid d.positive m

theorem old (i : ℕ) (b : i≤n+4) :
    site X (m+1) (f i)=site X m (g (skip 0 1 i)) := by
  have w := d.work
  have l : i<n+5 := by omega
  have c := w.cell i l
  have h := d.stage m
  have a : (active X).minPt ≤ f i := by rw [w.left];exact d.front.le (by omega) (by omega)
  have t : f i<(active X).pivot := by rw [w.pivot];exact d.front.strict l (by omega)
  have u : f i ∈ (active X).pts := List.mem_of_mem_take (c.left h.ctrl)
  have e : shiftPt X (f i)=g (skip 0 1 i) := c.mate h.ctrl
  rw [h.siteMid a t u,e]

theorem before (m i : ℕ) (b : i≤n+4) :
    col X g m (liftAt 2 (2*(m+1)) i)=(Block.mk X m).φ (f i) := by
  have q : liftAt 2 (2*(m+1)) i=liftAt 2 (2*m) (skip 0 1 i) := by
    unfold skip liftAt B;split_ifs <;> omega
  rw [q,mark];exact (d.old i b).symm

theorem bound (m : ℕ) : col X g m (stop n m)≤(expand X m).length := by
  have b : g (n+6)<X.length := (d.side.strict (Nat.lt_succ_self _) le_rfl).trans_eq d.tail
  rw [mark_last]
  cases m with
  | zero => rw [expand_zero,List.length_dropLast];change g (n+6)≤_;omega
  | succ j =>
    have p : (Block.mk X j).P≤g (n+6) := by
      change (active X).pivot≤_
      rw [d.work.pivot]
      exact ((d.front.le (by omega) le_rfl).trans_lt d.sep).le.trans
        (d.side.le (Nat.zero_le _) (by omega))
    exact (d.stage j).in_φ p b

theorem range (m : ℕ) (b : i≤n+6) :
    (Block.mk X m).P≤g i ∧ g i<X.length := by
  refine ⟨?_,(d.side.strict (by omega : i<n+7) le_rfl).trans_eq d.tail⟩
  change (active X).pivot≤_
  rw [d.work.pivot]
  exact ((d.front.le (by omega) le_rfl).trans_lt d.sep).le.trans
    (d.side.le (Nat.zero_le _) (by omega))

theorem stretch (p : Track V (col X g m) (stop n m)) :
    Stretch K f (col X g m) 2 (2*(m+1)) (n+4) := by
  refine ⟨by decide,?_,d.before m⟩
  rw [lift_high (by omega),show n+4+2*(m+1)=stop n m by rw [stop_eq];omega]
  exact p.extend (Exact.prior (d.stage m))

theorem price (p : Track V (col X g m) (stop n m)) (a : 0< i) (b : i≤n+4) :
    width K (f i)=more 2 (2*(m+1)) (i-1) := by
  have e := d.front.edge (i-1) (by omega)
  have u := (d.stretch p).inner_len (i:=i-1) (by omega)
  rw [Nat.sub_add_cancel a] at e u
  rw [Exact.width_eq e]
  exact u


theorem rate (p : Track V (col X g m) (stop n m)) (a : 0< i) (b : i≤n+6) :
    width K (g i)=more 2 (2*(m+1)) (i-1) := by
  have h := d.stage m
  have r := d.range m b
  rcases Nat.lt_or_ge i 3 with l|l
  · have v : Vertical X f g i := by
      rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
      · exact d.first
      exact d.blue
    have e : ((K).row (g i)).pivot=f i := v.pivot
    rw [Exact.pivot h (h.complex r.1 r.2 v.large),e]
    exact d.price p a (by omega)
  rw [more,if_neg (by omega)]
  apply Exact.rate h r.1 r.2
  right;right
  by_cases s : i≤5
  · have e : ((K).row (g i)).pivot=f 3 := d.guard i l s
    rw [e,d.price p (by decide) (by omega)];rfl
  have v := d.high (i-6) (by omega)
  have e : ((K).row (g i)).pivot=f (4+(i-6)) := by
    have z := v.pivot
    rw [Function.comp_apply,skip,lift_high (by unfold B;omega),show 4+(i-6)+2*(1-0)=i by omega] at z
    exact z
  rw [e,d.price p (by omega) (by omega),more,if_neg (by omega)]

theorem widened (p : Track V (col X g m) (stop n m)) :
    Stretch K g (col X g (m+1)) 2 (2*(m+1)) (n+6) := by
  apply stretch_high (d.stage m) (by decide) (d.side.slice (by omega))
  · exact fun i l => d.range m l
  intro i l
  have e := d.rate p (Nat.succ_pos i) l
  exact e

theorem track (m : ℕ) : Track (expand X m) (col X g m) (stop n m) := by
  induction m with
  | zero =>
    have b := d.bound 0
    rw [expand_zero,stop_eq,Nat.mul_zero,Nat.add_zero,at_zero] at b
    rw [expand_zero,stop_eq,Nat.mul_zero,Nat.add_zero]
    exact ((d.side.slice (Nat.le_succ _)).trim (List.dropLast_prefix _) b).switch (fun _ _ => at_zero _ _ _)
  | succ m ih =>
    have a := (d.widened ih).data
    rw [lift_high (by omega)] at a
    rw [stop_eq]
    exact a

theorem grow : Stretch K f (col X g m) 2 (2*(m+1)) (n+4) := d.stretch (d.track m)

theorem order (m : ℕ) : col X g m (stop n m)< col X g (m+1) 0 := by
  have h := d.stage m
  have r := d.range m (Nat.zero_le _)
  have a := h.frontLength r.1
  have b := (h.prior (le_refl _) r.1).length_le
  rw [h.before] at b
  have c : col X g (m+1) 0=(Block.mk X m).φ (g 0) := mark (m+1) 0
  rw [c]
  exact (d.bound m).trans_lt (b.trans_lt (a ▸ Nat.lt_succ_self _))

#print axioms track

end Twin
end YNext.Band
