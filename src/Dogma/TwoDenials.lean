import Dogma.PastMention
set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Denials
open Receipt Later Redress Redress.Cooperate




def was (v : When) (a : Ledger) (x : Book) (o : Offer) (p : Protest) :=
  p.denial.act == .issue && p.denial.address.whenAt.earlier o.act.time &&
  p.lifted.all (p.denial.address.whenAt.through ·) &&
  (a.entries.zip x.reports).any fun z =>
    let s := Series.context a.file z.1 z.2
    z.1.paid.uid != o.act.uid &&
    identifies a.file x.base z.1.paid.time z.1.papers p &&
    addressed s p.denial.address && hadGround v s z.2 p.denial &&
    z.2.atReply.all (p.denial.address.whenAt.earlier ·)

def Was (v : When) (a : Ledger) (x : Book) (o : Offer) (p : Protest) :=
  p.denial.act=.issue ∧ p.denial.address.whenAt.earlier o.act.time=true ∧
  (∀ t, p.lifted=some t → p.denial.address.whenAt.through t=true) ∧
  ∃ e r, (e,r) ∈ a.entries.zip x.reports ∧ e.paid.uid≠o.act.uid ∧
    Identifies a.file x.base e.paid.time e.papers p ∧
    Directed (Series.context a.file e r) p.denial.address ∧
    Ground v (Series.context a.file e r) r p.denial ∧
    ∀ t, r.atReply=some t → p.denial.address.whenAt.earlier t=true

theorem was_iff (v a x o p) : was v a x o p=true ↔ Was v a x o p := by
  have all (f : Moment → Bool) (u : Option Moment) :
      u.all f=true ↔ ∀ t, u=some t → f t=true := by cases u <;> simp [Option.all]
  simp only [was,Was,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.any_eq_true,all,
    identifies_iff,addressed_iff,ground_iff,and_assoc]
  constructor
  · rintro ⟨b,c,d,⟨e,r⟩,m,k⟩;exact ⟨b,c,d,e,r,m,k⟩
  · rintro ⟨b,c,d,e,r,m,k⟩;exact ⟨b,c,d,(e,r),m,k⟩

def direction (a : Ledger) (x : Book) (o : Offer) (p : Protest) :=
  addressed (Portion.checked (tender a x o) (request a o p)).scene p.denial.address

def second (v : When) (i : Input) (x : Book) (o : Offer) :=
  PastMention.history i.ledger x o && o.protest.any (direction i.ledger x o) &&
  i.prior.all (was v i.ledger x o)

def Separate (v : When) (i : Input) (x : Book) (o : Offer) :=
  PastMention.HistoryAt i.ledger x o ∧
  (∃ p, o.protest=some p ∧
    Directed (Portion.checked (tender i.ledger x o) (request i.ledger o p)).scene p.denial.address) ∧
  ∀ p, i.prior=some p → Was v i.ledger x o p

theorem second_iff (v i x o) : second v i x o=true ↔ Separate v i x o := by
  cases p : o.protest <;> cases q : i.prior <;>
    simp [second,Separate,PastMention.history_iff,p,q,Option.any,Option.all,
      direction,addressed_iff,was_iff,and_assoc]

def inspect (v : When) (i : Input) : Option Book := do
  let x ← Ordered.check i.ledger
  if i.offer.all (fun o => retained i.ledger x o || second v i x o) then some x else none

def Course (v : When) (i : Input) (x : Book) :=
  Ordered.Tracked i.ledger x ∧ ∀ o, i.offer=some o →
    Unspent i.ledger x o ∨ Separate v i x o

theorem inspect_iff (v i x) : inspect v i=some x ↔ Course v i x := by
  simp only [inspect,Course,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Ordered.check_iff]
  cases i.offer <;> simp [Option.all,retained_iff,second_iff]

theorem two {v i x} (h : inspect v i=some x) (no : PastMention.inspect i=none) :
    ∃ o p, i.offer=some o ∧ i.prior=some p ∧ Separate v i x o ∧ Was v i.ledger x o p := by
  obtain ⟨j,g⟩ := (inspect_iff ..).mp h
  have neg : ¬PastMention.CourseAt i x := by rw [←PastMention.inspect_iff,no];simp
  cases u : i.offer with
  | none => exact (neg ⟨j,by simp [u]⟩).elim
  | some o =>
    rcases g o u with old|s
    · exact (neg ⟨j,by simp [u,old]⟩).elim
    cases k : i.prior with
    | none => exact (neg ⟨j,by simp [u,k,s.1]⟩).elim
    | some p => exact ⟨o,p,rfl,rfl,s,s.2.2 p k⟩

def examine (clock : Window) (v : When) (w : Scope) (c : Cause) (i : Input) :=
  (inspect v i).map (decideOn clock v w c i)

theorem examine_iff (clock v w c i r) :
    examine clock v w c i=some r ↔ ∃ x, Course v i x ∧ decideOn clock v w c i x=r := by
  rw [examine,Option.map_eq_some']
  simp only [inspect_iff]

theorem range_iff (clock v w c i z) :
    (examine clock v w c i).bind Result.protectedPart = some z ↔
      ∃ x, Course v i x ∧ Covered clock v w i x z := by
  simp only [examine,←inspect_iff,←allowed_iff]
  cases inspect v i <;> simp [decideOn,Option.map,Option.bind]

theorem prior_iff (clock v w c i) :
    (examine clock v w c i).any Result.previous = true ↔
      ∃ x p, Course v i x ∧ i.prior=some p ∧ Continuing v i.ledger x p := by
  simp only [examine,←inspect_iff]
  cases inspect v i <;> cases kp : i.prior <;>
    simp [decideOn,priorOpen,kp,Option.map,Option.any,continuing_iff]

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Denials
