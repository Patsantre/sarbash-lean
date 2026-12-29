import Dogma.CoactorNoticeAudit
import Dogma.TeamWholeLedger




set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Priority.Notice.Unsplit

def approved (f : File) (t : Moment) :=
  valid f && f.a.book.parts.isEmpty &&
    Whole.choice f.a.book (f.signs.map extract) f.due none && f.due.earlier t && slot f t

def Basis (f : File) (t : Moment) :=
  Agreed f ∧ f.a.book.parts=[] ∧ Whole.Current f.a.book (f.signs.map extract) f.due none ∧
    f.due.earlier t=true ∧ OpenSlot f t

theorem basis (f t) : approved f t=true ↔ Basis f t := by
  have emp (ps : List Part) : ps.isEmpty=true ↔ ps=[] := by cases ps <;> simp [List.isEmpty]
  simp only [Basis,approved, Bool.and_eq_true,valid_iff,emp,Whole.criterion,slot_iff,and_assoc]

def planFor (f : File) (t : Moment) : Option Duty :=
  if approved f t then
    some ⟨f.a.book.header.debt.creditor,f.a.book.header.debt.deal,f.due,t,
      f.a.front,f.a.rule,groups f t,f.a.last⟩
  else none

theorem details (f t p) : planFor f t=some p ↔
    Basis f t ∧ p=⟨f.a.book.header.debt.creditor,f.a.book.header.debt.deal,f.due,t,
      f.a.front,f.a.rule,groups f t,f.a.last⟩ := by
  unfold planFor
  rw [← basis]
  split
  · rename_i h
    rw [Option.some.injEq,eq_comm,and_iff_right h]
  · rename_i h
    simp [h]

theorem needed (f t xs) : (∃ p, planFor f t=some p ∧ Covers p.required xs) ↔
    Basis f t ∧ Requirement f t xs := by
  constructor
  · rintro ⟨p,h,k⟩
    obtain ⟨c,rfl⟩ := (details ..).mp h
    exact ⟨c,(groups_iff ..).mp k⟩
  · rintro ⟨c,k⟩
    exact ⟨_,(details ..).mpr ⟨c,rfl⟩,(groups_iff ..).mpr k⟩



def seen (f : File) (d : Letter) : Option Bool :=
  if present f d && approved (before f d.time) d.time &&
    register (before f d.time) d && directed f f.a.last d
  then some (cleared f d.time) else none

theorem seen_iff (f d b) : seen f d=some b ↔
    Recorded f d ∧ Basis (before f d.time) d.time ∧ (b=true ↔ First f d.time) := by
  have gate : (present f d && approved (before f d.time) d.time &&
      register (before f d.time) d && directed f f.a.last d)=true ↔
      Recorded f d ∧ Basis (before f d.time) d.time := by
    simp only [Bool.and_eq_true,present_iff,basis,register_iff,separated_iff,delivery]
    constructor
    · rintro ⟨⟨⟨⟨a,z⟩,c⟩,_,j⟩,w⟩
      exact ⟨⟨a,z,w,j⟩,c⟩
    · rintro ⟨⟨a,z,w,j⟩,c⟩
      exact ⟨⟨⟨⟨a,z⟩,c⟩,c.2.2.2.2,j⟩,w⟩
  unfold seen
  rw [← and_assoc,← gate,← cleared_iff]
  split
  · rename_i h
    rw [and_iff_right h,Option.some.injEq,eq_comm]
    exact Bool.eq_iff_iff
  · rename_i h
    simp [h]

theorem failed (f d) : seen f d=some false ↔
    Recorded f d ∧ Basis (before f d.time) d.time ∧ Missed f d.time := by
  simp [seen_iff,missed_iff]

end Dogma.Personal.Team.Book.Account.Priority.Notice.Unsplit
