import TR.Boundary

/-! Five operations with index 1 after the truncation. The exact statement
connects a word of original operations to a two-point control at slot n. -/
namespace IBLP.Shift.TR
open WF030

def link (a b : ℕ) : Line := ⟨1,[a,b],[]⟩
def hatch (a b : ℕ) : Line := ⟨3,[0,1,2,a,b],[]⟩
def gate (n : ℕ) := seed n++[link (slot n) ((seed n).length+1)]
def word (n : ℕ) := (n+3) :: (List.replicate (n+2) 0 ++ List.replicate 5 1)
def stairsOnly (n : ℕ) := seed n++[link (slot (n+1)) ((seed n).length+1)]

variable {X : Diagram} {T : List ℕ} {a b : ℕ}

theorem road_low (pre : four <+: X) (d : Road X 3 T a) :
    Road X 1 (2::3::T) a := by
  have u := Tiles.A_road.lift (show base <+: four from List.prefix_append _ _)
  have v := u.lift pre
  induction d with
  | last e => exact v.more e
  | more _ e ih => exact ih.more e

theorem begin_hatch (ha : 2<a) (hb : a<b) (t : List ℕ) :
    ∃ v, family b (quad 0 1 a b) (2::t) = hatch a b :: v := by
  have e : ordered [0,1,a,b,2] = [0,1,2,a,b] := by
    apply orderedUnique
    · exact List.Perm.cons 0 (List.Perm.cons 1
        (List.perm_append_comm (l₁:=[a,b]) (l₂:=[2])))
    simp;omega
  have m : member b (quad 0 1 a b) (2::t) 0 = hatch a b := by
    change Line.mk 3 (ordered [0,1,a,b,2]) [] = _
    rw [e];rfl
  rw [family,if_neg (by simp),List.range_succ_eq_map,List.map_cons,m]
  exact ⟨_,rfl⟩

theorem first_one (pre : four <+: X) (d : Road X 3 T a)
    (s : Sound (X++[start a (X.length+1)])) :
    op (X++[start a (X.length+1)]) 1=X++[hatch a (X.length+1)] := by
  have lo := d.ends.1
  have hi := d.ends.2
  refine first_rule pre s (r:=quad 0 1 a (X.length+1))
    (by exact Nat.zero_lt_succ _) (by change 3≤4;decide) ?_ ?_
  · change Line.mk 2 [0,1,a,3+(X.length+1-3)] [] = _
    rw [show 3+(X.length+1-3)=X.length+1 by omega];rfl
  rw [(road_low pre d).gap_eq]
  exact begin_hatch (by omega) (by omega) (3::T)

theorem first_two (pre : four <+: X) (d : Road X 3 T a)
    (s : Sound (X++[start a (X.length+1)])) :
    op (op (X++[start a (X.length+1)]) 1) 1 = X++[link a (X.length+1)] := by
  have e0 := first_one pre d s
  have s1 := s.next 1
  rw [e0] at s1 ⊢
  refine first_rule pre s1 (r:=link a (X.length+1))
    (by exact Nat.zero_lt_succ _) (by change 1≤4;decide) ?_ ⟨[],rfl⟩
  change Line.mk 1 [a,1+(X.length+1-1)] [] = _
  rw [show 1+(X.length+1-1)=X.length+1 by omega];rfl

theorem lift_line (a b : ℕ) (la : 4<a) (lb : a<b) (hi : b≤X.length)
    (read : line X b=start a b)
    (path : Path IBLP.D (X++[link b (X.length+1)])) :
    op (X++[link b (X.length+1)]) 1 = X++[start a (X.length+1)] := by
  let Y := X++[link b (X.length+1)]
  have hl : Y.length=X.length+1 := by simp [Y]
  have act : active Y=link b (X.length+1) := by simp [Y,active]
  have cut : (active Y).pivot=b := by rw [act];rfl
  have pure : Plain.Pure Y := by rw [Plain.Pure,act];rfl
  have s : Sound Y := sound030.ofPath path
  have pos : 0<(active Y).pivot := by rw [cut];omega
  have f : Frame Y := ⟨s.ready pos,s.rows⟩
  have fixed (x : ℕ) (e : x<b) : shiftPt Y x=x := by rw [Plain.addr pure,cut,if_pos e]
  have moved : shiftPt Y b=X.length+1 := by
    rw [Plain.addr pure,cut,if_neg (by omega : ¬b<b),hl];omega
  have e : replacement Y = start a (X.length+1) := by
    rw [replacement,rootLine,cut,lineInitial (X:=X) (List.prefix_append _ _) hi (by omega),read,
      Plain.stars pure]
    simp only [pushLine,start,List.map_cons,List.map_nil,moved,fixed 2 (by omega),
      fixed 3 (by omega),fixed 4 (by omega),fixed a lb]
  obtain ⟨u,g⟩ := f.ready.start
  have dl : Y.dropLast=X := List.dropLast_concat
  change op Y 1=_
  rw [op,if_neg (by omega),if_pos rfl,Plain.raw pure f (clean path),
    show copies Y 1=copy Y by rfl,g,dl,hl,e,List.take_append,List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left,List.take_succ_cons,List.take_zero]

theorem cut2 (n : ℕ) :
    run op (zeros (seed (n+1)) (n+2)) [1,1]=stairsOnly n := by
  have p := below_run (seed_path (n+1)) (List.replicate (n+2) 0)
  change Path IBLP.D (zeros _ _) at p
  rw [first_step] at p ⊢
  exact first_two (by rw [seed_eq];exact layers_prior _) (by rw [seed_eq];exact layers_road _)
    (sound030.ofPath p)

theorem stairs_path (n : ℕ) : Path IBLP.D (stairsOnly n) := by
  rw [←cut2]
  exact below_run (below_run (seed_path (n+1)) _) _

theorem cut3 (n : ℕ) :
    op (stairsOnly n) 1 = seed n++[start (slot n) ((seed n).length+1)] := by
  refine lift_line _ _ (slot_low _) (slot_mono _) ?_ ?_ (stairs_path n)
  · have h := seed_len n
    have u : slot (n+1)<slot (n+2) := slot_mono (n+1)
    omega
  rw [seed_eq,layers_row]

theorem cut5 (n : ℕ) :
    run op (op (stairsOnly n) 1) [1,1] = gate n := by
  have p := (sound030.ofPath (stairs_path n)).next 1
  rw [cut3] at p ⊢
  have d := (layers_road n).lift (show layers n <+: seed n by
    rw [seed_eq,layers_next];exact List.prefix_append _ _)
  exact first_two (by rw [seed_eq];exact layers_prior _) d p

theorem address (n : ℕ) : run op IBLP.D (word n) = gate n := by
  rw [word,run,List.foldl_cons,List.foldl_append]
  have e := cut2 n
  simp only [zeros,run,seed,List.foldl_cons,List.foldl_nil] at e
  rw [show List.replicate 5 (1 : ℕ)=[1,1,1,1,1] by rfl,List.foldl_cons,List.foldl_cons,e]
  have g := cut5 n
  simp only [run,List.foldl_cons,List.foldl_nil] at g ⊢
  exact g

theorem gate_path (n : ℕ) : Path IBLP.D (gate n) := by
  rw [←address];exact below_run (.here _) _

theorem gate_low (n : ℕ) : R (seed n)<R (gate n) := by
  apply proper_lt (sound030.ofPath (gate_path n)) (List.prefix_append _ _)
  simp [gate]

#print axioms address
#print axioms gate_low
end IBLP.Shift.TR
