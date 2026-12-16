import YNext.StairRows

/-! Every proper descendant of 01, at arbitrary depth, is covered.
On such diagrams every genuine default branch with a positive pivot
is exactly the raw copy sequence followed by dropping its last row. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Stair
open WF030 Tiles Tiles.Mode

theorem high (g : Site (layer n) i) (a : 2 ≤ dim (line (layer n) i)) :
    ∃ k t, k≤n ∧ t≤k ∧ 0<t ∧ i=addr k t := by
  rcases find g with rfl|rfl|⟨k,t,h,l,rfl⟩
  · rw [(first_two n).1] at a
    exact (by decide : ¬ 2 ≤ dim ⟨1,[0,1],[]⟩) a |>.elim
  · rw [(first_two n).2] at a
    exact (by decide : ¬ 2 ≤ dim ⟨1,[0,1,2],[]⟩) a |>.elim
  rw [dim_at h l] at a
  exact ⟨k,t,h,l,by omega,rfl⟩

theorem ports (g : Site (layer n) i) (p : 0<j) (a : j<dim (line (layer n) i)) :
    dim (line (layer n) ((line (layer n) i).dst j))=j ∧
    OpenTop (line (layer n) ((line (layer n) i).dst j)) := by
  obtain ⟨k,t,h,l,_,rfl⟩ := high g (by omega)
  rw [dim_at h l] at a
  rw [(profile h l).back j a.le]
  obtain ⟨m,rfl⟩ : ∃ m, j=m+1 := ⟨j-1,by omega⟩
  have r : m<k := by omega
  change dim (line (layer n) (addr k m))=m+1 ∧ OpenTop (line (layer n) (addr k m))
  rw [OpenTop,dim_at h r.le,(profile h r.le).period,if_neg r.ne]
  exact ⟨rfl,le_rfl⟩

theorem cuts (g : Site (layer n) i) (p : 0<dim (line (layer n) i)) :
    Matches (line (layer n) i) (line (layer n) (line (layer n) i).pivot) ∧
    (dim (line (layer n) (line (layer n) i).pivot)=dim (line (layer n) i) →
      OpenTop (line (layer n) (line (layer n) i).pivot)) := by
  obtain ⟨e,b⟩ := cut_low g
  rw [e]
  have w := no_high_axis (n:=n) p (by omega)
  constructor
  · exact (show _=0 ∨ _=1 from Nat.le_one_iff_eq_zero_or_eq_one.mp w).imp_right Or.inl
  intro l
  have q : dim (line (layer n) i)=1 := by omega
  rw [q,show spine 1=1 by rfl,(first_two n).1] at l
  exact (by decide : dim ⟨1,[0,1],[]⟩ ≠ 1) l |>.elim

theorem low (g : Site (layer n) i) (m : dim (line (layer n) i) ≤ 1)
    (p : 0<(line (layer n) i).father) : dim (line (layer n) (line (layer n) i).father)≤1 := by
  rcases find g with rfl|rfl|⟨k,t,h,l,rfl⟩
  · rw [(first_two n).1] at p
    exact (Nat.lt_irrefl 0 p).elim
  · rw [(first_two n).2]
    exact no_high_axis (n:=n) (by decide : 0<1) (by omega)
  rw [(parent h l).father]
  rw [dim_at h l] at m
  rw [show t=0 by omega,col]
  exact no_high_axis (by omega) (by omega)

theorem audit (n : ℕ) : Audit (layer n) := by
  refine ⟨planar n,fun g => straight g,fun g p q => ports g p q,
    fun g p => cuts g p,?_,?_,?_,?_⟩
  · intro i j g p l u h
    have v : Site (layer n) j := ⟨((straight g).pin p).1.trans_le u.le,l⟩
    rw [zero g] at h
    exact Nat.lt_irrefl 0 ((straight v).positive h)
  · intro i j g p l u h
    obtain ⟨k,t,b,v,m,rfl⟩ := high g p
    rw [(profile b v).back 1 (by omega)] at l
    change start k ≤ j at l
    change start k+t>j at u
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [headPt,(profile b v).back 0 (by omega)] at h
    exact head_not_used b (show r<k by omega) h
  · intro i g m p h
    exact (h.not_gt (Nat.lt_succ_of_le (low g m p))).elim
  intro i j g p l u h
  obtain ⟨k,t,b,v,m,rfl⟩ := high g p
  have w := isolated b v m u
  have left := u.le
  have z : start k≤j := (Nat.le_add_right _ _).trans left
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le z
  unfold addr at w left
  rw [headPt,(profile b v).back 0 (by omega)] at h
  have e : r=k := by
    by_contra d
    exact head_not_used b (show r<k by omega) h
  subst r
  have q := profile b (Nat.le_refl k)
  change Visit (layer n) (addr k t) (addr k k)
  refine ⟨by rw [dim_at b le_rfl];omega,by rw [dim_at b le_rfl,q.period,if_pos rfl],
    ?_,?_⟩
  · rw [headPt,headPt,q.back 0 (by omega),(profile b v).back 0 (by omega)]
  intro j jg _ ju
  rw [Nat.le_antisymm jg (isolated b v m ju)]
  exact .refl

theorem four_path : Path IBLP.D four := Path.belowB.trans (Path.append four _)

theorem audited (m : ℕ) : Audit (op four m) := by
  match m with
  | 0 => exact audit 0
  | 1 =>
    change Audit (List.take 4 (layer 1))
    exact (audit 1).trim (List.take_prefix _ _)
  | m+2 => rw [expand_op (by decide)];exact audit _

theorem proper (p : Path four X) (e : X≠four) : Audit X := by
  rcases unroll p with h|⟨_,m,q⟩
  · exact (e h.symm).elim
  exact (audited m).descend (four_path.next m ((sound030.ofPath four_path).always m)) q

theorem no_fill (p : Path four X) (e : X≠four) (h : 0<(active X).pivot) (m : ℕ) :
    IBLP.expand X m=(copies X m).dropLast ∧
    fs X m=(copies X m).dropLast ∧
    op X (m+2)=(copies X (m+1)).dropLast := by
  have g := four_path.trans p
  have b := (proper p e).start (sound030.ofPath g) h
  exact ⟨b.exact_expand g m,b.exact_fs g m,b.exact_op g m⟩

#print axioms audit
#print axioms proper
#print axioms no_fill
end Stair
end YNext
