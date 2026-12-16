import YNext.ArrowMove

/-! Every actual preparation in every finite layer has a physical
simulation. In one pass the copied endpoint may gain many ribbons,
each with an independently determined number of new lower cells. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

open OneY OneY.RootGeometry OneY.PairPTO.Native
variable {M N : Mountains} {F G J : Grid} {d : ℕ}


theorem pair_filled {P : ℕ→Prop}
    (get : ∀ i, i=A t ∨ i=B (t+1) → ∀ j, j≤more (B (q+1)) (2*d) i →
      P (liftAt (B (q+1)) (2*d) i+j))
    (early : t<q → u=t)
    (hit : t=q → t≤u ∧ u≤t+d)
    (late : q<t → u=t+d) : P (A u) ∧ P (B (u+1)) := by
  have last := get _ (.inr rfl) 0 (Nat.zero_le _)
  have first := get _ (.inl rfl) 0 (Nat.zero_le _)
  rw [Nat.add_zero] at first last
  rcases lt_trichotomy t q with l|l|l
  · rw [early l]
    rw [lift_low (by unfold A B;omega)] at first
    rw [lift_low (by unfold B;omega)] at last
    exact ⟨first,last⟩
  · subst t
    obtain ⟨lo,hi⟩ := hit rfl
    have at_alpha (j : ℕ) (z : j≤2*d) : P (A q+j) := by
      have v := get _ (.inl rfl) j (by rw [more,if_pos (B_step q).symm];exact z)
      rwa [lift_low (by rw [B_step];omega : A q<B (q+1))] at v
    refine ⟨?_,?_⟩
    · rw [show A u=A q+2*(u-q) by unfold A B;omega]
      exact at_alpha _ (by omega)
    rcases hi.eq_or_lt with eq|lt
    · rw [lift_high le_rfl] at last
      rw [show B (u+1)=B (q+1)+2*d by unfold B;omega]
      exact last
    rw [show B (u+1)=A q+(2*(u-q)+1) by unfold A B;omega]
    exact at_alpha _ (by omega)
  have e := late l
  rw [lift_high (by unfold A B;omega)] at first
  rw [lift_high (by unfold B;omega)] at last
  rw [show A u=A t+2*d by unfold A B;omega,show B (u+1)=B (t+1)+2*d by unfold B;omega]
  exact ⟨first,last⟩


namespace Deal
variable {p : Deal}
namespace Pass
variable (s : Pass p X F G b)
local notation "K" => Block.mk X b
local notation "W" => expand X (b+1)
local notation "V" => expand X b
local notation "N₀" => p.edge b
local notation "L" => p.edge (b+1)
local notation "E" => p.new (b+1)
local notation "T₁" => p.moved (b+1)
local notation "Z" => grid p X b F G
local notation "P₀" => p.point (p.srcShape p.src)
local notation "P₁" => p.point (p.dstShape (p.edge b))
include s

theorem emit (l0 : l≤p.depth) (a : p.src≤j) (u : j≤p.last)
    (c : j=p.src → ¬p.prior l t) (y : j=p.last → p.prior l t)
    (old : Par p.old l (p.back (b+1) j l t) j i) :
    Ports W Z p.dstShape (E i) (E j) l t := by
  let r := p.back (b+1) j l t
  have z := p.back_bounds (b+1) j l t
  have cr : j=p.src → ¬p.prior l r := by
    intro h
    have t0 : p.layer≤l := le_of_not_gt (fun g => c h (.inl g))
    rw [show r=t from p.back_eq (p.frozen t0 _ _) _]
    exact c h
  have yr : j=p.last → p.prior l r := by
    intro h
    exact (y h).imp_right fun g => ⟨g.1,z.1.trans_lt g.2⟩
  let A₀ := Arrow W (Z (E i)) (Z (E j)) (p.after (b+1) i) (p.after (b+1) j) l
  have get : ∀ x, x=A r ∨ x=B (r+1) → ∀ m, m≤more (B (p.floor l+1)) (2*p.add (b+1) i l) x →
      A₀ (liftAt (B (p.floor l+1)) (2*p.add (b+1) i l) x+m) :=
    fun _ q _ m => s.lifted a u l0 old cr yr q m
  have w : A₀ (A t) ∧ A₀ (B (t+1)) := by
    refine pair_filled (t:=r) get (fun h => (z.2.1 h).symm) ?_ ?_
    · intro h
      rw [p.copy_level old h.ge,h]
      exact z.2.2.1 h
    intro h
    rw [p.copy_level old h.le]
    exact z.2.2.2 h
  have eq := (p.known u y (b+1)).symm
  unfold Ports
  rw [p.actual (old.lt.trans_le u)]
  exact ⟨w.1.reshape (fun _ _ => rfl) eq,w.2.reshape (fun _ _ => rfl) eq⟩

theorem read (v : l≤p.depth) (u : y≤L) (q : beta (p.dstShape y) l t≤p.room (b+1) y)
    (e : Par p.next l t y x) : Ports W Z p.dstShape x y l t := by
  rcases p.dispatch v u q e with ⟨r,a⟩|⟨j,i,w,h,rfl,rfl,c,z,f⟩
  · exact s.before v r a e
  exact s.emit v w h c z f

theorem next : Strip p X F Z (b+1) := by
  refine ⟨⟨s.lines,fun u => s.clear (Nat.le_of_lt_succ u),
    fun v u => s.read v (Nat.le_of_lt_succ u)⟩,
    fun _ h => s.fixed h,s.first,?_⟩
  intro i l
  rw [←p.last_at]
  exact s.mark l

end Pass

theorem strips (a : Input p X F) (b : ℕ) : ∃ G, Strip p X F G b := by
  induction b with
  | zero => exact ⟨F,a.initial⟩
  | succ b ih =>
    obtain ⟨G,w⟩ := ih
    exact ⟨_,Pass.next (p:=p) ⟨a,w⟩⟩

theorem advance (p : Deal) (s : Full X p.old F p.depth p.cap (p.last+1))
    (valid : Path IBLP.D X) (b : ℕ) :
    ∃ Y G, Path IBLP.D Y ∧ Full Y (native (Numeric.expand p.word b)) G p.depth p.cap
      (Numeric.expand p.word b).values.length ∧ Descent Y X := by
  obtain ⟨Z,h,a⟩ := p.clip s valid
  obtain ⟨G,v⟩ := strips a b
  have pos := a.positive
  have len := (a.stage 0).ne
  have e : fs Z b=expand Z b := by rw [fs,if_neg pos.ne']
  rw [p.edge_len]
  exact ⟨fs Z b,G,a.valid.trans (fs_path (sound030.ofPath a.valid) _),by
    rw [e];exact (p.coincide b).draw v.finish,Chart.control_descent valid h
      (List.ne_nil_of_length_pos len) _⟩

#print axioms Pass.read
#print axioms advance
end Deal
end YNext.Tower
