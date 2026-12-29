import Dogma.CessionDates



set_option autoImplicit false
namespace Dogma.Cession.Mail

def sample (b : Box) (t : Moment) (a : Option Move) :=
  {b with letters:=b.letters.filter (fun l => l.reached != some t || a==some l.about)}

theorem inSample (b t a m) : seen (sample b t a) t m=true ↔
    priorDelivery b t m=true ∨ a=some m ∧ seen b t m=true := by
  simp only [seen,sample,priorDelivery,List.any_eq_true,List.mem_filter,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨l,⟨i,u|v⟩,h⟩
    · exact .inl ⟨l,i,h,u⟩
    have k := ((effective_iff ..).mp h).1.1
    exact .inr ⟨v.trans (congrArg some k),l,i,h⟩
  · rintro (⟨l,i,h,j⟩|⟨k,l,i,h⟩)
    · exact ⟨l,⟨i,.inl j⟩,h⟩
    exact ⟨l,⟨i,.inr (k.trans (congrArg some ((effective_iff ..).mp h).1.1.symm))⟩,h⟩

theorem trialAllowed (b t a) : Permitted b (sample b t a) t := by
  intro m
  rw [inSample]
  refine ⟨Or.inl,?_⟩
  rintro (h|⟨_,u⟩)
  · obtain ⟨l,i,v⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨l,i,((Bool.and_eq_true ..).mp v).1⟩
  exact u

theorem trialComplete (b k t ms) (p : Permitted b k t) :
    let a := last k t ms
    (a=none ∨ ∃ m∈ms,a=some m) ∧ last (sample b t a) t ms=a := by
  have below (a) (h : ∀ m,a=some m → seen k t m=true) (xs)
      (q : Silent k t xs) : Silent (sample b t a) t xs := by
    intro m j
    apply Bool.eq_false_iff.mpr
    intro u
    have no := q m j
    have yes : seen k t m=true := by
      rcases (inSample ..).mp u with r|⟨r,_⟩
      · exact (p m).1 r
      exact h m r
    rw [no] at yes; contradiction
  dsimp only
  cases a : last k t ms with
  | none => exact ⟨Or.inl rfl,(none_iff ..).mpr (below none (by simp) ms ((none_iff ..).mp a))⟩
  | some m =>
    obtain ⟨yes,l,r,eq,h⟩ := (last_iff ..).mp a
    have w : m ∈ ms := by
      rw [eq]
      clear eq
      induction l with
      | nil => exact .head _
      | cons x xs ih => exact .tail _ ih
    have g : seen (sample b t (some m)) t m=true :=
      (inSample ..).mpr (Or.inr ⟨rfl,(p m).2 yes⟩)
    refine ⟨Or.inr ⟨m,w,rfl⟩,(last_iff ..).mpr ⟨g,l,r,eq,?_⟩⟩
    exact below (some m) (by intro i e;cases e;exact yes) _ h

def steady (b : Box) (t : Moment) (ms : List Move) (q : Option Move → Bool) :=
  let test := fun a => q (last (sample b t a) t ms)==q (last b t ms)
  test none && ms.all (fun m => test (some m))

theorem steady_iff (b t ms q) : steady b t ms q=true ↔
    ∀ k,Permitted b k t → q (last k t ms)=q (last b t ms) := by
  simp only [steady,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨u,w⟩ k p
    obtain ⟨a,v⟩ := trialComplete b k t ms p
    have g : q (last (sample b t (last k t ms)) t ms)=q (last b t ms) := by
      rcases a with eq|⟨m,i,eq⟩
      · rw [eq];exact u
      rw [eq];exact w m i
    exact (congrArg q v.symm).trans g
  intro h
  exact ⟨h _ (trialAllowed _ _ none),fun m _ => h _ (trialAllowed _ _ (some m))⟩

def addressed (first p : Person) (a : Option Move) :=
  p == (match a with | some m => m.next | none => first)

theorem samePerson (b t ms first p) : steady b t ms (addressed first p)=true ↔
    ∀ k,Permitted b k t → (p=target k t first ms ↔ p=target b t first ms) := by
  rw [steady_iff]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  rw [Bool.eq_iff_iff]
  simp only [addressed,target,beq_iff_eq]
  rfl

end Dogma.Cession.Mail
