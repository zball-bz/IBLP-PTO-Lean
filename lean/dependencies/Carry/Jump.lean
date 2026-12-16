import Carry.Drop

/-!
An arbitrary finite number of public roots fits *below the very same
point* in the first window with one more moving band. This yields a
strict separation already at width two, in every positive dimension.
-/
namespace OneY.PairPTO.Window.Jump
open Ordinal
variable {r H i t : ℕ}

noncomputable abbrev host (r : ℕ) := model (r+1) 0
abbrev Space (r : ℕ) := Point (r+1) 0

def Row (r H : ℕ) (f : ℕ → Space r) :=
  f H=(host r).init 0 ∧ f (H+1)=(host r).init 1 ∧
    ∀ a b, a<b → b<H+2 → lt (f a) (f b)

theorem Row.paid {f : ℕ → Space r} (g : Row r H f)
    (a : i≤r) (h : t≤H) : Use i (f t) (f H) (f (H+1)) := by
  rw [g.1,g.2.1]
  have b : Use i ((host r).init 0) ((host r).init 0) ((host r).init 1) :=
    (host r).base ⟨by omega,Or.inl (by omega)⟩ le_rfl
  rcases h.eq_or_lt with e|e
  · rw [e,g.1];exact b
  apply b.weaker
  rw [←g.1]
  exact g.2.2 _ _ e (by omega)

theorem reflectRow {f : ℕ → Space r} (a : Row r H f) :
    ∃ g : ℕ → Space r, (∀ i j, i<j → j<H+1 → lt (g i) (g j)) ∧
      (∀ i, i<H+1 → lt (g i) (f H)) ∧
      ∀ i t, Admits r H i t → t≤H → Use i (g t) (g H) (f H) := by
  have adm {i t} (h : i≤r) : Admits (r+1) 0 i t := ⟨by omega,.inl (by omega)⟩
  obtain ⟨g,m,b,_,_,z⟩ := (host r).answer f H (H+1) r H (Nat.zero_le _)
    (Nat.lt_succ_self H) (by intros;omega) (fun x y h u => a.2.2 _ _ h (by omega))
    (adm le_rfl) le_rfl (a.paid le_rfl le_rfl)
  refine ⟨g,m,b,?_⟩
  intro i t h u
  have ir := Nat.le_of_lt_succ h.1
  have l : i<r ∨ i=r ∧ t<H := by have := h.2;omega
  exact z i t H (adm ir) (Nat.zero_le _) u (by omega) l (a.paid ir u)

theorem row (r H : ℕ) : ∃ f, Row r H f := by
  induction H with
  | zero => exact ⟨(host r).init,rfl,rfl,fun _ _ l h => (host r).start l h⟩
  | succ H ih =>
    obtain ⟨f,a⟩ := ih
    obtain ⟨g,mono,bd,_⟩ := reflectRow a
    let h := fun j => if j<H+1 then g j else f (j-1)
    refine ⟨h,by simp [h,a.1],by simp [h,a.2.1],?_⟩
    intro i j ij h'
    unfold h;split_ifs
    · exact mono _ _ ij (by omega)
    · rcases (show H≤j-1 by omega).eq_or_lt with e|e
      · rw [←e];exact bd i (by omega)
      exact lt_trans (bd i (by omega)) (a.2.2 _ _ e (by omega))
    · omega
    exact a.2.2 _ _ (by omega) (by omega)

theorem site (r H : ℕ) :
    ∃ A : Model r H (Space r) lt, lt (A.init (H+1)) (right (r+1) 0) := by
  classical
  obtain ⟨f,h⟩ := row r H
  obtain ⟨g,a,b,p⟩ := reflectRow h
  let v := fun j => if j<H+1 then g j else f H
  have m : ∀ {i j}, i<j → j<H+2 → lt (v i) (v j) := by
    intro i j ij b'
    unfold v;split_ifs <;> first | omega | exact a _ _ ij (by omega) | exact b i (by omega)
  have start {i t} (q : Admits r H i t) (l : t≤H) :
      Use i (v t) (v H) (v (H+1)) := by
    simpa [v,l] using p i t q l
  refine ⟨⟨Use,v,m,start,lt_trans,fun l e => e.weaker l,Use.trans,?_⟩,?_⟩
  · intro F c u k t _ cu _ inc hk tc ed
    have l : k<r+1 := hk.1
    obtain ⟨e,sm,bd,fix,inside,last⟩ := (host r).answer F c u k t (Nat.zero_le _) cu
        (by intros;omega) inc ⟨by omega,.inl l⟩ tc ed
    refine ⟨e,sm,bd,fix,?_,?_⟩
    · intro i t x y q _ f g h
      exact inside _ _ _ _ ⟨Nat.lt_succ_of_lt q.1,.inl q.1⟩ (Nat.zero_le _) f g h
    intro i t x q _ f g
    exact last _ _ _ ⟨Nat.lt_succ_of_lt q.1,.inl q.1⟩ (Nat.zero_le _) f g
  · change lt (v (H+1)) _
    have e : (host r).init 1=right (r+1) 0 := Point.ext (orig_at _ _ (by decide))
    rw [show v (H+1)=f H by simp [v],h.1,←e]
    exact (host r).start (by decide) (by decide)

theorem gap (r : ℕ) : ceiling r < orderType (r+1) 0 := by
  apply lt_of_le_of_lt _ (typein_lt_type lt (right (r+1) 0))
  apply ciSup_le
  intro H
  obtain ⟨A,z⟩ := site r H
  have later : lt (A.embed (right r H)) (right (r+1) 0) := by rwa [A.embed_right]
  let f : Point r H → {x : Space r // lt x (right (r+1) 0)} :=
    fun x => ⟨A.embed x,by
      rcases top x with eq|l
      · rw [eq];exact later
      exact lt_trans (A.moves l) later⟩
  let e : (@lt r H) ↪r Subrel lt (fun x => lt x (right (r+1) 0)) :=
    ⟨⟨f,fun _ _ h => A.unique (congrArg Subtype.val h)⟩,A.faithful⟩
  exact e.ordinal_type_le

open Relax
theorem strict_two (r : ℕ) : fixed (r+1) 2 < cost (r+1) 2 := by
  rw [Cap.two_cols (Nat.zero_lt_succ r)]
  exact (Stamp.lower r).trans_lt ((gap r).trans (Narrow.sharp (r+1) 0 (by omega)))

theorem sandwich (r : ℕ) : fixed (r+1) 2 ≤ ceiling r ∧
    ceiling r < orderType (r+1) 0 ∧ orderType (r+1) 0<cost (r+1) 2 ∧
    cost (r+1) 2<ceiling (r+1) := by
  rw [Cap.two_cols (Nat.zero_lt_succ r)]
  exact ⟨Stamp.lower r,gap r,Narrow.sharp _ _ (by omega),
    (small _ 1 _ le_rfl (by decide)).trans (strict _ _)⟩

#print axioms gap
#print axioms strict_two
#print axioms sandwich
end OneY.PairPTO.Window.Jump
