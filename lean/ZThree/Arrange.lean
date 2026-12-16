import ZThree.RayTable

/-! Constructing a genuine board with prescribed values on
precisely the active numerical addresses. This is the only
construction needed for a projection, a last exit change, or
an extension of the marked path. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable [_root_.Countable M.R] [_root_.Countable M.F]
    {p q : M.N → Obj D} {n : M.N} {x₀ : X}

structure Realizes (n : M.N) (p q : M.N → Obj D) (d : Obj D) : Prop where
  board : Board t d
  sheet : Lab.sheet d=n
  positions : ∀ i, Arith.Moves.on A n i → pos d i=p i
  links : ∀ i, Arith.Moves.on A n i → hot A n i → J d i=q i

theorem assemble (H : Gauge W K P G) (l : Live A n) (m : Normalize A n)
    (a : W.has g) (b : W.has h) (i : Writes (natObj D) (Arith.Moves.on A n) p g)
    (j : Writes (natObj D) (fun y => Arith.Moves.on A n y ∧ hot A n y) q h) :
    ∃ d, W.has d ∧ Realizes t n p q d := by
  let u := board D n g h (top D)
  have k : W.has u := Scope.pair (Scope.down H.numbers.omega (nat_mem _ _))
    (Scope.pair a (Scope.pair b H.numbers.zero))
  have lp : Positions t u := by
    simp only [Positions,u,sheet_board,labels_board]
    exact i.same fun _ p => by rw [pos,labels_board];exact (i.value (nat_inj D) p).symm
  have rp : Heads t u := by
    simp only [Heads,u,sheet_board,arrows_board]
    exact j.same fun _ p => by rw [J,arrows_board];exact (j.value (nat_inj D) p).symm
  have f : sheet u=n := sheet_board _
  obtain ⟨w,y,e,c,p',q'⟩ := complete_board t H k (f.symm ▸ l) (f.symm ▸ m) lp rp (body_board _)
  refine ⟨w,y,e,c.trans f,?_,?_⟩
  · intro x r
    have z := p'.trans (show labels u=g from labels_board _)
    erw [pos,z]
    exact i.value (nat_inj D) r
  intro x r s
  have z := q'.trans (show arrows u=h from arrows_board _)
  erw [J,z]
  exact j.value (nat_inj D) ⟨r,s⟩

theorem build {p q : X → M.N → Obj D} (a : Active W τ x₀)
    (v : Live A n) (m : Normalize A n)
    (d : Datum H (extra τ) (fun z => p z.1 (digit z.2)))
    (e : Datum H (extra τ) (fun z => q z.1 (digit z.2))) :
    ∃ w, W.has w ∧ Realizes t n (p x₀) (q x₀) w := by
  let τ' := extra τ
  have b := a.extra (Scope.down H.numbers.omega (nat_mem D n))
  have j := (Datum.snd H τ).fst.digit
  have k := (Datum.snd H τ').digit
  have z := cert_on (t:=t) j k
  have h := cert_hot (t:=t) j k
  have r : Obj.Route (extra τ') (extra τ) (fun u => (u.1.1,u.2)) := by
    rintro _ (rfl|⟨u,rfl⟩)
    · exact .inl rfl
    exact Obj.Route.fst _ (Obj.Route.fst _ u.property)
  obtain ⟨g,u,y⟩ := term_table (H:=H) (τ:=extra τ) (L:=fun z i => Arith.Moves.on A (digit z.2) i)
    (f:=fun z => p z.1) b z (d.comp r)
  obtain ⟨f,s,w⟩ := term_table (H:=H) (τ:=extra τ) (L:=fun z i =>
    Arith.Moves.on A (digit z.2) i ∧ hot A (digit z.2) i)
    (f:=fun z => q z.1) b (z.and h) (e.comp r)
  dsimp only at w y
  erw [digit_num] at w y
  exact assemble t H v m u s y w

#print axioms assemble
#print axioms build
end GapStudy.ThreeSort.Local.Obj.Lab
