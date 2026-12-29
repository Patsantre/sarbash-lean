import Dogma.FormerPeriod
set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Period

def stop (f : Record) (xs : List Edit) := endOf f.loan (xs.map Edit.row)
def shown (f : Record) (xs : List Edit) :=
  xs.filter fun x => decide (x.row.version.day ≤ f.loan.cut)
def startOK (f : Record) (xs : List Edit) :=
  Chain.initial f.loan.file && dated f.original && !f.loan.advance.explicit &&
  EventKeys.distinct (f.loan.first.key :: keys (xs.map Edit.row))

def process (f : Record) : Nat → State → List Edit → List State
  | _,s,[] => [s]
  | n,s,x::xs =>
    if check f n x then
      (vote f.loan (stop f xs) x.row).options.bind fun b =>
        process f x.row.version.day (stepAt f s x b) xs
    else []

def decideTerms (f : Record) (xs : List Edit) :=
  let ys := shown f xs
  if startOK f ys then process f f.loan.first.day (opening f) ys else []

inductive RecordOf (f : Record) : Nat → State → List Edit → State → Prop
 | done n s : RecordOf f n s [] s
 | more {n s x xs b z t} :
     check f n x=true → Choice f.loan (stop f xs) x.row b → Next f s x b z →
     RecordOf f x.row.version.day z xs t → RecordOf f n s (x::xs) t

theorem process_iff (f n s xs t) : t ∈ process f n s xs ↔ RecordOf f n s xs t := by
  constructor
  · induction xs generalizing n s with
    | nil =>
      simp [process]
      rintro rfl
      exact .done _ _
    | cons x xs ih =>
      rw [process]
      split
      · next h =>
        intro m
        obtain ⟨b,p,r⟩ := Joint.collect.mp m
        exact .more h ((vote_iff ..).mp p) ((next_iff ..).mp rfl) (ih _ _ r)
      simp
  intro a
  induction a with
  | done => exact List.mem_cons_self ..
  | @more n s x xs b z t h p r _ ih =>
    rw [process, if_pos h]
    exact Joint.collect.mpr ⟨b,(vote_iff ..).mpr p,by rw [(next_iff ..).mpr r]; exact ih⟩

theorem decide_iff (f xs t) :
    t ∈ decideTerms f xs ↔ Opening f.loan ∧ dated f.original=true ∧
      f.loan.advance.explicit=false ∧
      EventKeys.Unique (f.loan.first.key :: keys ((shown f xs).map Edit.row)) ∧
      RecordOf f f.loan.first.day (opening f) (shown f xs) t := by
  simp only [decideTerms]
  split
  · next e =>
    simp [startOK,opening_iff,EventKeys.distinct_iff,and_assoc] at e
    simp [e.1,e.2.1,e.2.2.1,e.2.2.2,process_iff]
  · next e =>
    simp only [startOK,opening_iff,EventKeys.distinct_iff,Bool.and_eq_true,Bool.not_eq_true,and_assoc] at e
    simp only [List.not_mem_nil,false_iff]
    exact fun h => e ⟨h.1,h.2.1,by simp [h.2.2.1],h.2.2.2.1⟩

def latest : Text → List Edit → Text
  | a,[] => a
  | _,x::xs => latest x.text xs

theorem terms (f n s xs t) (h : RecordOf f n s xs t) :
    t.debt=latest s.debt xs := by
  induction h with
  | done => rfl
  | more _ _ rule _ ih => rw [ih,rule.1,latest]

theorem sameDebtor (f xs a) (ok : a ∈ decideTerms f xs) :
    a.debt=latest f.original (shown f xs) :=
  terms _ _ _ _ _ ((decide_iff ..).mp ok).2.2.2.2

def Possible (f : Record) : Nat → List Edit → Prop
  | _,[] => True
  | n,x::xs => check f n x=true ∧ (∃ b, Choice f.loan (stop f xs) x.row b) ∧
      Possible f x.row.version.day xs

theorem possible_iff (f n s xs) : (∃ t, RecordOf f n s xs t) ↔ Possible f n xs := by
  induction xs generalizing n s with
  | nil => exact ⟨fun _ => trivial,fun _ => ⟨s,.done _ _⟩⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨t,k⟩
      cases k with
      | more a b _ h => exact ⟨a,⟨_,b⟩,(ih _ _).mp ⟨_,h⟩⟩
    · rintro ⟨a,⟨b,w⟩,y⟩
      obtain ⟨t,k⟩ := (ih x.row.version.day (stepAt f s x b)).mpr y
      exact ⟨t,.more a w ((next_iff ..).mp rfl) k⟩



theorem freedom (f xs) :
    (∃ a ∈ decideTerms f xs, a.debt=latest f.original (shown f xs)) ↔
      startOK f (shown f xs)=true ∧ Possible f f.loan.first.day (shown f xs) := by
  by_cases st : startOK f (shown f xs)=true
  · constructor
    · rintro ⟨a,ok,_⟩
      exact ⟨st,(possible_iff ..).mp ⟨a,((decide_iff ..).mp ok).2.2.2.2⟩⟩
    · rintro ⟨_,k⟩
      obtain ⟨a,ka⟩ := (possible_iff _ _ (opening f) _).mpr k
      have ok : a ∈ decideTerms f xs := by simp [decideTerms,st,process_iff,ka]
      exact ⟨a,ok,sameDebtor _ _ _ ok⟩
  simp [decideTerms,st]
end Dogma.Personal.Amend.FormerRate.Period
