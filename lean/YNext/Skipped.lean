import YNext.PowerImages

/-! The translation is not surjective. For every alphabet and every
width after its initial boundary, the open gap between two successive
translated words contains an entire intervening physical block. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open IBLP.Shift.AtBlock
open YNext.Tower
variable {f g : Sizes} {a : ℕ} {Z : Diagram}

open YCompare.Flat (root pair)

theorem below_stage (d h : ℕ) : Shift.R (initial d h).out<Shift.R (stageAt d h) := by
  let w := Web.atBand d h d le_rfl
  let v := sound030.ofPath w.ready.valid
  have t := w.ready.block 0
  have z := YCompare.fs_lt v (List.ne_nil_of_length_pos t.ne) h
  rw [fs,if_neg t.pos.ne'] at z
  exact ((path_le (v.ofPath w.ready.reach) (Path.ofPrefix w.panel.pre)).trans_lt z).trans_le
    (path_le (sound030.ofPath (stage_valid d h)) w.path)

theorem at_first_fence (d : ℕ) :
    Shift.R (translate (powerAt d (firstWidth d)))≤Shift.R (fence d (firstWidth d)) := by
  cases d with
  | zero =>
    rw [base_zero,pair_eq]
    have u := sound030.ofPath (Bands.std 0)
    have b : pair <+: op (Bands.X 0) 0 := List.prefix_append _ _
    exact path_le (u.next _) (Path.ofPrefix (b.trans (u.nested (Nat.zero_le _))))
  | succ d =>
    rw [base_succ,translate_seed]
    exact band_bound _ _

theorem image_before_stage (a : firstWidth d≤h) :
    Shift.R (translate (powerAt d h))<Shift.R (stageAt d h) := by
  rcases a.eq_or_lt with e|e
  · subst h
    have z := fence_strict d (firstWidth d)
    rw [cap_power] at z
    exact (at_first_fence d).trans_lt (z.trans (below_stage _ _))
  rw [display_power e]
  exact below_stage _ _

theorem grow_raw (p : Path D X) (z : 0<(active X).pivot) (m : ℕ) :
    (expand X m).length<(expand X (m+1)).length := by
  have u := AtBlock.all p z m
  have h := u.in_φ (Nat.le_refl _) u.room
  rw [u.main_φ] at h
  exact h

theorem pos_band (d : ℕ) : 0<(active (Bands.X d)).pivot := by
  cases d with
  | zero => exact (Web.small.main.positive)
  | succ d => exact (Bands.blue d).positive

theorem intervening (d h : ℕ) :
    Shift.R (stageAt d h)<Shift.R (extraAt d (h+1)) := by
  rw [stageAt,extraAt,show d+2*(h+1)+5=d+2*h+7 by omega]
  have s := sound030.ofPath (Bands.std d)
  apply prefix_lt (s.next _) (s.nested (Nat.le_succ _))
  rw [expand_op (pos_band d) (d+2*h+4),expand_op (pos_band d) (d+2*h+5)]
  exact grow_raw (Bands.std d) (pos_band d) _

theorem skipped_interval (a : firstWidth d≤h) :
    Shift.R (translate (powerAt d h))<Shift.R (stageAt d h) ∧
    Shift.R (stageAt d h)<Shift.R (extraAt d (h+1)) ∧
    Shift.R (extraAt d (h+1))<Shift.R (translate (raised (powerAt d h))) :=
  ⟨image_before_stage a,intervening _ _,risen a⟩

theorem constant_between {x : Below} (l : Shift.R (translate s)<Shift.R x.val)
    (r : Shift.R x.val≤Shift.R (translate (raised s))) :
    decode x=raised s := by
  have a := (galois x (raised s)).mpr r
  have b : rho s<rho (decode x) := lt_of_not_ge (fun v => l.not_ge ((galois x s).mp v))
  exact rho_inj (le_antisymm a (by rw [raised_eq];exact Order.succ_le_iff.mpr b))

theorem not_image {x : Below} (l : Shift.R (translate s)<Shift.R x.val)
    (r : Shift.R x.val<Shift.R (translate (raised s))) :
    inImage x=false := by
  have e := constant_between l r.le
  rw [inImage,e,decide_eq_false_iff_not]
  exact fun h => r.ne (congrArg Shift.R h.symm)

theorem misses (a : firstWidth d≤h) {x : Below}
    (l : Shift.R (stageAt d h)≤Shift.R x.val)
    (r : Shift.R x.val≤Shift.R (extraAt d (h+1))) :
    decode x=raised (powerAt d h) ∧ inImage x=false := by
  obtain ⟨u,_,w⟩ := skipped_interval a
  exact ⟨constant_between (u.trans_le l) (r.trans w.le),
    not_image (u.trans_le l) (r.trans_lt w)⟩

#print axioms skipped_interval
#print axioms misses
end YNext.Book
