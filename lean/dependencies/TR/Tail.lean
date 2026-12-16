import TR.Windows

/-! Both cases of the last decoration. The first row of W is the common
root of the appended diagram Y, not necessarily the last row of W. -/
namespace IBLP.Shift.TR
open WF030 Ordinal
open scoped Ordinal
variable {Y V W : Diagram}

def socket (V W : Diagram) (r : Rows (V++W)) (nonempty : W≠[]) : Link where
  first := V++W
  base := V.length+1
  bound := by
    have a := List.length_pos_iff.mpr nonempty
    rw [List.length_append];omega
  rows := r

theorem pos_tail (s : Link) (p : Path IBLP.D Y) (cut : 0 < (active Y).pivot) (i : ℕ) :
    op (s.join Y) i=s.join (op Y i) := s.op_eq (sound030.ofPath p) (clean p).kinds cut i

theorem finish (n : Y≠[]) : Y.dropLast++[active Y] = Y := by
  rw [active,List.getLast?_eq_some_getLast n];exact List.dropLast_append_getLast _

theorem flat_tip (s : Link) (p : Path IBLP.D Y) (ne : Y≠[]) (cut : (active Y).pivot=0) :
    s.join Y = s.join Y.dropLast ++ [link s.base ((s.join Y.dropLast).length+1)] := by
  have a := List.length_pos_iff.mpr ne
  have e := finish (s.has_more ne)
  rw [s.drop ne,s.active_eq ne,last_line (sound030.ofPath p) (clean p) a cut] at e
  have t : (s.join Y.dropLast).length+1=s.first.length+Y.length := by
    rw [Link.join,List.length_append,List.length_map,List.length_dropLast];omega
  rw [t,←e]
  simp only [Link.ren,pushLine,List.map_cons,List.map_nil,s.zero,s.pos a,link]

theorem flat_latch (r : Rows (V++W)) (w : W≠[]) (p : Path IBLP.D Y) (ne : Y≠[])
    (cut : (active Y).pivot=0) :
    (socket V W r w).join Y =
       latch V (W++Y.dropLast.map (socket V W r w).ren) := by
  rw [flat_tip (socket V W r w) p ne cut,latch,Link.join,show (socket V W r w).first=V++W by rfl,
      List.append_assoc V W];rfl

theorem flat_cases (r : Rows (V++W)) (w : W≠[]) (p : Path IBLP.D Y) (ne : Y≠[])
    (cut : (active Y).pivot=0)
    (joined : Path IBLP.D ((socket V W r w).join Y)) (m : ℕ) :
    op ((socket V W r w).join Y) (m+2) =
    series V (W++Y.dropLast.map (socket V W r w).ren) (m+2) := by
  rw [flat_latch r w p ne cut] at joined ⊢
  exact full_latch joined m

theorem lifted_addr (r : Rows (V++W)) (w : W≠[]) (j L x : ℕ) :
    slide (V.length+1) L j ((socket V W r w).addr x) =
      if x=0 then V.length+1+j*L else V.length+W.length+j*L+x := by
  have a := List.length_pos_iff.mpr w
  by_cases u : x=0
  · subst x
    rw [Link.zero,if_pos rfl,show (socket V W r w).base=V.length+1 by rfl,slide,if_neg (by omega)]
  rw [Link.pos _ (by omega),show (socket V W r w).first=V++W by rfl,List.length_append,
      if_neg u,slide,if_neg (by omega)];omega

theorem lifted_tile (r : Rows (V++W)) (w : W≠[]) (Y : Diagram) (j : ℕ) :
    let L := W.length+Y.length
    tile V (W++Y.map (socket V W r w).ren) j =
       W.map (pushLine (slide (V.length+1) L j)) ++
       Y.map (pushLine (fun x => if x=0 then V.length+1+j*L else V.length+W.length+j*L+x)) := by
  dsimp only
  rw [tile,List.map_append,List.length_append,List.length_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  have h : slide (V.length+1) (W.length+Y.length) j ∘ (socket V W r w).addr =
      (fun x => if x=0 then V.length+1+j*(W.length+Y.length)
                   else V.length+W.length+j*(W.length+Y.length)+x) := by
    funext x; exact lifted_addr r w j _ _
  simp only [Function.comp_apply,Link.ren,pushLine,List.map_map,h]

noncomputable section
def mass : List Diagram → Ordinal.{0}
  | [] => 0
  | X::Xs => ω ^ R X + mass Xs

theorem mass_app (P Q : List Diagram) : mass (P++Q)=mass P+mass Q := by
  induction P with
  | nil => simp [mass]
  | cons x P ih => rw [List.cons_append,mass,ih,mass,add_assoc]

theorem mass_replicate (Y : Diagram) (n : ℕ) :
    mass (List.replicate n Y) = ω ^ R Y * (n:Ordinal.{0}) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.replicate_succ',mass_app,ih,mass,mass,add_zero,Nat.cast_succ,mul_add,mul_one]

theorem mass_down (P : List Diagram) (p : Path IBLP.D Y) (ne : Y≠[]) (n m : ℕ) :
    mass (P++List.replicate m (op Y n)) < mass (P++[Y]) := by
  have d : R (op Y n)<R Y := step_lt (sound030.ofPath p) ⟨ne,n,rfl⟩
  rw [mass_app,mass_replicate,mass_app,mass,mass,add_zero]
  exact add_lt_add_right (opow_mul_lt_opow (natCast_lt_omega0 m) d) _

theorem mass_pop (P : List Diagram) : mass P < mass (P++[[]]) := by
  rw [mass_app,mass,mass,rank_empty,opow_zero,add_zero]
  exact lt_add_one _
end

#print axioms pos_tail
#print axioms flat_cases
#print axioms lifted_tile
#print axioms mass_down
#print axioms mass_pop
end IBLP.Shift.TR
