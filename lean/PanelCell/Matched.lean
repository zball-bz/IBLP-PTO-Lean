import PanelCell.Records

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Identification of the inserted list in each paired interval.
If the list has positive length, the matching ray forces a retained
star. Its actual pivot chain reaches the high region by uniqueness
of the bottom of a descending strand. -/
namespace Ordinary
open Encodable IBLP IBLP.WF030 IBLP.Shift
variable {k s t r x y z : ℕ}
variable (d : Scan genuine s r k t)
local notation "K" => blockAt k
local notation "N" => lengthAt s
local notation "R" => readLine r
include d

theorem rises (c : IBLP.WF030.Cell R x y z) (h : middle k s t y≠[]) :
    (K).retains N z ∧ (K).P≤z ∧ ((K).pad z).length=(middle k s t y).length ∧
      ∃ j, (K).P≤j ∧ Strand (line (K).X) x j z := by
  have c0 := (cell_std r x y z).mpr c
  have q : midLen genuine k s t y≠0 := by
    rw [mid_length]
    exact fun e => h (List.length_eq_zero_iff.mp e)
  obtain ⟨l,a,b⟩ := d.wide c0 q
  have z0 := d.retain _ _ _ c0 l
  rw [keeps_std,nxt_std] at z0
  have f := d.got.old b
  have v := (d.work.red _ _ _ c0 l).2
  have e := d.work.arrows _ _ _ c0
  have p := (f.rayWidth v a).1
  have m := f.rayPad v a
  rw [le_std,P_std] at p
  rw [len_std,pad_std,read_nums,mid_length] at m
  refine ⟨z0,p,m,?_⟩
  rcases stars d.got.src.1 f.gate v with g|⟨_,_,_,sm,_⟩
  · rwa [e.qeq] at g
  rw [le_std,base_std] at a
  exact (sm.not_ge a).elim

theorem filled (c : IBLP.WF030.Cell R x y z) :
    (K).fill N z=middle k s t y := by
  have a := scanData d
  have g := (verified_std d.got.verified).1
  have h := g.hits ((Nat.sub_le (lengthAt s) 1).trans_lt a.hi)
  have r : IBLP.WF030.Cell ((K).row N) x y z := by rw [a.row];exact c
  have b : middle k s t y=inner ((K).front N) ((K).φ x) ((K).φ y) := by
    rw [middle,output d.got,(d.work.arrows _ _ _ ((cell_std ..).mpr c)).qeq]
  by_cases e : middle k s t y=[]
  · rcases g.recorded (a.row.symm ▸ a) h r with v|v
    · exact v.trans e.symm
    exact v.trans b.symm
  obtain ⟨p,_,_,j,q,w⟩ := rises d c e
  obtain ⟨l,z',_,_,u⟩ := g.read_cell a.lo a.hi h r p
  have high : (K).P≤l := q.trans_eq (strand_unique w z')
  rw [u,if_pos high];exact b.symm

theorem matched : (K).WellFilled N R := by
  refine ⟨scanData d,?_,?_,?_⟩
  · intro x y z c
    rw [filled d c]
    exact (List.pairwise_cons.mp (List.pairwise_append.mp (cross d c).sorted).1).2
  · intro x y z c v m
    rw [filled d c] at m
    exact ((cross d c).inRange m).2
  intro x y z c h
  rw [filled d c] at h ⊢
  obtain ⟨_,l,b,_⟩ := rises d c h
  exact ⟨l,b.ge⟩

theorem scan_arc :
    (frame d.got.out.1.stem).Arc ((K).φ (R).pivot)
      (middle k s t (R).center) ((K).φ (R).center) := by
  have p := d.got.path d.work.central
  rw [mid_std,pivot_std,center_std,φ_std,φ_std] at p
  exact (arc_frame d.got.out.1.stem ..).mp p

theorem full_family : FamilyData ((K).full N) ((K).φ N) ((K).pad N) := by
  have w := scan_arc d
  have h : (frame d.got.out.1.stem).raw <+: (K).front N :=
    ⟨[],by rw [List.append_nil];exact output d.got⟩
  exact (matched d).family (rows_std d.got.out) h w

theorem central_pad : (K).pad N=middle k s t (R).center := by
  have h : (frame d.got.out.1.stem).raw <+: (K).front N :=
    ⟨[],by rw [List.append_nil];exact output d.got⟩
  exact (matched d).align (rows_std d.got.out) h (scan_arc d)

#print axioms matched
#print axioms full_family
end Ordinary

end
end GapStudy.ThreeSort.Local.Arith.Moves
