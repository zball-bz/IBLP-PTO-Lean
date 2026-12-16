import YNext.Sheet
import YCompare.Comparison

/-! Every real first expansion of 1-Y(1,4) has an explicit display
in the 022 tree, with no bound on its number of letters. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {i j l m n t x y z : ℕ}

open OneY.PairPTO.Native
variable {P Q : Profile} {D₁ D₂ : ℕ→ℕ→ℕ} {bound bounds : ℕ→ℕ}
variable {b c p r₀ u : ℕ}


namespace Twin
variable (d : Twin X f g n)

def pow (n : ℕ) := ofWord (power 2 n)

theorem height (l : i≤n) : (pow n).height i=i := power_height (by decide : 0<2) l

theorem end_pow (l : i≤n) : (pow n).endAt n i=stop n i := by
  rw [Profile.endAt,height l]

theorem linear {a : ℕ} (b : a<2) (l : j≤n)
    (p : ((level (word (power 2 n)) a).row t).parent j=some i) :
    j=i+1 ∧ t≤ i := by
  have q := (level (word (power 2 n)) a).parent_source p
  rw [power_height b l] at q
  obtain ⟨x,rfl⟩ : ∃ x, j=x+1 := ⟨j-1,by omega⟩
  rw [power_parent b (by omega) (by omega)] at p
  rw [←Option.some.inj p]
  exact ⟨rfl,Nat.le_of_lt_succ q⟩

include d

theorem sub (l : i≤n) : expand X i <+: expand X n :=
  (d.stage 0).ready.more (d.stage 0).ctrl l

theorem chain (l : j≤n) : Track (expand X n) (col X g j) (stop n j) :=
  (d.track _).extend (d.sub l)

theorem apart (l : i<j) (u : j≤n) :
    col X g i (stop n i) < col X g j 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
    · exact d.order _
    exact ((ih b (by omega)).trans_le ((d.track j).le (Nat.zero_le _) le_rfl)).trans (d.order _)

theorem room (l : i≤n) : col X g i (stop n i) ≤ (expand X n).length :=
  (d.bound i).trans (d.sub l).length_le

theorem original (l : 0< i) (u : i≤n+6) : (line X (g i)).pivot<g 0 := by
  have b : ∀ t, t≤n+6 → f t<g 0 :=
    fun t h => (d.front.le h le_rfl).trans_lt d.sep
  rcases Nat.lt_or_ge i 3 with p|p
  · rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · rw [d.first.pivot];exact b _ (by omega)
    · rw [d.blue.pivot];exact b _ (by omega)
  rcases le_or_gt i 5 with e|e
  · rw [d.guard i p e];exact b _ (by omega)
  have h := (d.high (i-6) (by omega)).pivot
  rw [Function.comp_apply,skip,lift_high (by unfold B;omega),
    show 4+(i-6)+2*(1-0)=i by omega] at h
  rw [h]
  exact b _ (by omega)

theorem clear_first (l : 0< i) (u : i≤stop n 0) :
    Quiet (expand X n) (pow n) (col X g) n 0 (col X g 0 i) := by
  rw [stop_eq] at u
  rw [at_zero]
  right;left
  have e := d.sub (Nat.zero_le n)
  rw [expand_zero] at e
  have b : g i≤X.dropLast.length := by
    rw [List.length_dropLast]
    have := (d.side.strict (by omega : i<n+7) le_rfl).trans_eq d.tail
    omega
  have z := d.side.pos l (by omega)
  rw [at_zero,lineInitial e b z,←lineInitial (List.dropLast_prefix _) b z]
  exact d.original l (by omega)

theorem clear_succ (l : j<n) (u : i≤stop n (j+1)) (a : free (j+1) i) :
    Quiet (expand X n) (pow n) (col X g) n (j+1) (col X g (j+1) i) := by
  have z := (d.track (j+1)).pos a.1 u
  have b := ((d.track (j+1)).le u le_rfl).trans (d.bound _)
  apply Quiet.change (X:=expand X (j+1)) _ (lineInitial (d.sub l) b z)
  right;right
  refine ⟨j,?_⟩
  simp only [height l.le,end_pow l.le,Nat.lt_succ_self,true_and]
  rcases a with ⟨pos,h|h⟩
  · exact ⟨i,⟨pos,.inl h⟩,by unfold stop H B;omega,
      (d.lower (m:=j) pos (by unfold B;omega : i≤B (j+1))).pivot⟩
  rcases le_or_gt i (B (j+2)+1) with b|b
  · exact ⟨B (j+1)+1,⟨by omega,.inr (by omega)⟩,by unfold stop H;omega,d.guard_copy h b⟩
  obtain ⟨t,rfl⟩ : ∃t, i=H (j+2)+t := ⟨i-H (j+2),by unfold H;omega⟩
  have r : t≤n := Nat.le_of_add_le_add_left (show H (j+2)+t ≤ H (j+2)+n from u)
  exact ⟨H (j+1)+t,⟨by unfold H;omega,.inr (by unfold H;omega)⟩,
    Nat.add_le_add_left r _,d.top_copy t r⟩

theorem sheet : Full (expand X n) (pow n) (col X g) n (n+1) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro j l
    rw [end_pow (Nat.le_of_lt_succ l)]
    exact d.chain (Nat.le_of_lt_succ l)
  · intro j l
    rw [end_pow (Nat.le_of_lt_succ l)]
    exact d.room (Nat.le_of_lt_succ l)
  · intro i j l u
    rw [end_pow (by omega : i≤n)]
    exact d.apart l (Nat.le_of_lt_succ u)
  · intro j i l r a
    rw [end_pow (Nat.le_of_lt_succ l)] at r
    rw [height (Nat.le_of_lt_succ l)] at a
    cases j with
    | zero => exact d.clear_first a.1 r
    | succ j => exact d.clear_succ (by omega) r a
  · intro i j t l _ p
    obtain ⟨rfl,h⟩ := linear (i:=i) (t:=t) (by decide : 0<2) (Nat.le_of_lt_succ l) p
    have q : i+1≤n := by omega
    have t1 : A t≤B (i+1) := by unfold A B;omega
    have t2 := B_le (Nat.succ_le_succ h)
    have b : B (i+1)≤stop n (i+1) := by unfold stop H B;omega
    have h₁ := d.track (i+1)
    refine ⟨?_,?_⟩
    · have z : 1≤A t := by unfold A;omega
      exact (d.lower z t1).extend (d.sub q) (h₁.pos z (t1.trans b))
        ((h₁.le (t1.trans b) le_rfl).trans (d.bound _))
    exact (d.lower (B_pos _) t2).extend (d.sub q) (h₁.pos (B_pos _) (t2.trans b))
      ((h₁.le (t2.trans b) le_rfl).trans (d.bound _))
  intro i j t l u _ p
  obtain ⟨rfl,_⟩ := linear (i:=i) (t:=t) (by decide : 1<2) (Nat.le_of_lt_succ l) p
  have q : i+1≤n := by omega
  unfold Upper
  rw [height (by omega : i≤n),height q]
  apply Vertical.extend (d.upper u) (d.sub q)
  · rw [Function.comp_apply,skip_top (by omega : i+1≤ i+2)]
    exact (d.track _).pos (by unfold H;omega) (Nat.add_le_add_left u.le _)
  rw [Function.comp_apply,skip_top (by omega : i+1≤ i+2)]
  exact ((d.track _).le (Nat.add_le_add_left u.le _) le_rfl).trans (d.bound _)

theorem reach : Path X (expand X n) := by
  cases n with
  | zero => rw [expand_zero];exact .ofPrefix (List.dropLast_prefix _)
  | succ m => exact (d.stage m).reaches

end Twin

open OneY.PairPTO (powerWord)

theorem initialized (n : ℕ) :
    ∃ X, Path (op (op IBLP.B 2) (n+4)) X ∧ Reads n (powerWord 2 n) X := by
  obtain ⟨X,f,g,p,d⟩ := twin_start n
  refine ⟨_,p.trans d.reach,d.valid.trans d.reach,power_shallow 2 n,?_,Twin.col X g,?_⟩
  · intro j l
    change j<(power 2 n).values.length at l
    rw [power_length] at l
    change (level (word (power 2 n)) 1).height j≤n
    rw [power_height (by decide : 1<2) (Nat.le_of_lt_succ l)]
    omega
  change Full _ _ _ _ (power 2 n).values.length
  rw [power_length]
  exact d.sheet

#print axioms Twin.sheet
#print axioms initialized
end YNext.Band
