import YNext.Crown

/-! The first gluing. The numerical powers are cofinal at a seed
and the corresponding physical displays are cofinal at its image. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


theorem powers_grow (d : ℕ) : StrictMono (fun n => rho (powerAt d n)) := by
  intro i j l
  apply strict_prefix (nested (seedWord (d+2)) l.le)
  change size (powerAt d i) < size (powerAt d j)
  rw [powerAt_size,powerAt_size];omega

theorem nonempty (l : rho s<rho t) : 0<size t := List.length_pos_iff.mpr (no_child l)

def powers (d : ℕ) : Lane where
  run n := (initial d n).page
  grow := powers_grow d
  cut n s b e := by
    obtain ⟨Q,r,k⟩ := (initial d (n+1)).written s b
    have v := crosses r (nonempty e)
    rw [next_fence] at v
    rw [←k,Panel.end_page]
    exact (stage_bound d n).trans_lt v

theorem cap_power (d h : ℕ) : (powers d).cap h=(initial d h).out := Panel.end_page _

theorem fence_strict (d h : ℕ) : Shift.R (fence d h)<Shift.R (powers d |>.cap h) := by
  rw [cap_power]
  apply crosses (.here _)
  rw [initial_word,powerAt_size];omega

theorem power_source (d : ℕ) (s : GeneratedExpr) :
    (powers d).source s ↔ rho s<rho (seedWord (d+2)) := by
  constructor
  · rintro ⟨n,u⟩
    exact u.trans_lt (YCompare.lower_child (s:=seedWord (d+2)) (by simp [seedWord,ZeroY.Expr.seed]) n)
  intro h
  exact (YCompare.source_step h).2

theorem band_ne (d : ℕ) : Bands.X d≠[] :=
  List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0<four.length)
    (Bands.anchor d).length_le)

theorem stage_strict (d h : ℕ) : Shift.R (stageAt d h)<Shift.R (Bands.X d) :=
  step_lt (sound030.ofPath (Bands.std d)) ⟨band_ne d,d+2*h+6,rfl⟩

theorem power_target (d : ℕ) (X : Diagram) :
    (powers d).target X ↔ Shift.R X<Shift.R (Bands.X d) := by
  constructor
  · rintro ⟨n,u⟩
    rw [cap_power] at u
    exact (u.trans (stage_bound d n)).trans_lt (stage_strict d n)
  intro h
  have g := sound030.ofPath (Bands.std d)
  obtain ⟨n,v,_⟩ := lt_step g h
  have k : op (Bands.X d) n <+: fence d n := g.nested (by omega)
  exact ⟨n,v.trans ((path_le (g.next _) (Path.ofPrefix k)).trans (fence_strict d n).le)⟩

def seedPage (d : ℕ) : Crown where
  toLane := powers d
  word := seedWord (d+2)
  diagram := Bands.X d
  valid_top := Bands.std _
  source_iff := power_source d
  target_iff := power_target d

#print axioms seedPage
#print axioms power_target
end YNext.Book
