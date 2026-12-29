import Dogma.PurposeRecord



set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Bilateral.Intent.Ties

theorem two (i j : Key) (d : i ≠ j) (v : Relation) (s : Sym v) (r : Reading) :
    Meaning [i,j] v r ↔ v i j = true := by
  have many : ∀ k ∈ [i,j], ∃ l ∈ [i,j], k ≠ l := by
    intro k h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),d⟩
    · exact ⟨_,List.mem_cons_self ..,Ne.symm d⟩
  have e : Covers [i,j] v ↔ v i j = true := by
    simp [Covers,d,Ne.symm d,s j i]
  cases r with
  | each => exact e
  | whole =>
    refine ⟨fun h => e.mp (covers h s many),?_⟩
    intro t f c
    refine ⟨i,List.mem_cons_self ..,j,List.mem_cons_of_mem _ (List.mem_cons_self ..),?_,t⟩
    intro z
    simp [Cuts,z] at c

def frame (f : File) (k : Key) : Frame :=
  ⟨k,f.left.debtor,f.left.creditor,[f.left,f.right]⟩

def doublet (f : File) (k : Key) : Pack :=
  ⟨frame f k,.yes,[⟨frame f k,f.left,f.right,f.tied⟩]⟩

theorem issued {f : File} (h : received f = true) (w : f.tied ≠ .conflict) (k : Key) :
    Fits (doublet f k) := by
  obtain ⟨_,_,_,_,_,_,d,a,b,c,_⟩ := (received_iff _).mp h
  have below : Below (ids (doublet f k)) (low (doublet f k)) (high (doublet f k)) := by
    intro i _ j _ m
    simp only [low,seen,doublet,List.any_cons,List.any_nil,Bool.or_false,
      Bool.and_eq_true,beq_iff_eq] at m
    simp [high,seen,doublet,m.1,m.2.2]
  refine ⟨rfl,a,?_,⟨f.left,List.mem_cons_self ..,by simp [forward,frame,doublet]⟩,
    ⟨f.right,List.mem_cons_of_mem _ (List.mem_cons_self ..),?_⟩,?_,?_,?_,below⟩
  · exact .cons (by simp [d]) (.cons (by simp) .nil)
  · simp [forward,frame,doublet,b,c]
  · simp [doublet,forward,frame,b,c]
  · exact .cons (by simp) .nil
  · simp [doublet,frame,d,w]

theorem outcome {f : File} (h : received f = true) (k : Key) (r : Reading)
    (m : f.tied = .yes ∨ f.tied = .no) (b : Bool) :
    b ∈ possible (doublet f k) r ↔ b = (f.tied == .yes) := by
  have ok := issued h (by rcases m with u|u <;> simp [u]) k
  have d := ((received_iff _).mp h).2.2.2.2.2.2.1
  have a := (atEnds ok).1.1
  have c := (atEnds ok).2.1
  have t (v : Relation) (w : Sym v) : Meaning (ids (doublet f k)) v r ↔
      v f.left.key f.right.key = true := two _ _ d v w r
  cases b
  · rw [no,t _ a]
    simp only [ok,true_and]
    rcases m with u|u <;> simp [low,seen,doublet,ids,frame,d,u,number]
  · rw [yes,t _ c]
    simp only [ok,true_and]
    rcases m with u|u <;> simp [high,seen,doublet,ids,frame,d,u,number]

theorem saleResult {f xs d p} (h : Written.purchase f xs d p = true) (k r b) :
    b ∈ possible (doublet f k) r ↔ b = true := by
  have e := (bargain_iff _).mp (((Written.purchase_iff _ _ _ _).mp h).2.2.2)
  rw [outcome e.1 k r (.inl e.2.2.1),e.2.2.1]
  rfl

theorem giftResult {f xs u v} (h : Written.gifts f xs u v = true) (k r b) :
    b ∈ possible (doublet f k) r ↔ b = false := by
  have e := (gifts_iff _).mp (((Written.apart _ _ _ _).mp h).1)
  rw [outcome e.1 k r (.inr e.2.2.1),e.2.2.1]
  rfl

end Dogma.Bilateral.Intent.Ties
