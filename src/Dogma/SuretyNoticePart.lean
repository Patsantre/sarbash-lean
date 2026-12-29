import Dogma.SendThenReplyCover





set_option autoImplicit false

namespace Dogma.SuretyNoticePart
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety

inductive Term where
  | unknown
  | established
  deriving DecidableEq, Repr

structure History where
  file : File
  papers : Papers
  receipts : Receipts
  term : Term

namespace History

def course (h : History) := h.papers.course
def cut (h : History) := h.file.atTime
def post (h : History) := mail h.file h.receipts


def withTerm (h : History) : Option Nat → History
  | none => {h with term := .unknown}
  | some n =>
    let x := h.course
    {h with term := .established, papers :=
      {h.papers with course := {x with notice := {x.notice with interval := n}}}}


def serve (h : History) (t : Moment) : History :=
  {h with papers := {h.papers with course := deliveredAt h.course t}}

end History

def Domain (h : History) (q : Point) : Prop :=
  InScope h.file h.papers q ∧ Exact.Ordered h.course h.cut ∧ Causal h.post h.papers.later

def check (h : History) : Option Point :=
  (point h.file).bind fun q =>
    if simple h.file && matchesNotice h.file h.papers q && h.cut.through h.file.seen &&
        Exact.ok h.course h.cut && h.papers.later.all (coherent h.post)
    then some q else none

theorem check_iff (h q) : check h = some q ↔ Domain h q := by
  simp only [check,Domain,InScope,← extract,← located,← Exact.ordered_iff,
    ← causal_iff,History.cut]
  cases a : point h.file with
  | none => simp
  | some p =>
    by_cases eq : p = q
    · subst p
      simp [Bool.and_eq_true,and_assoc]
    simp [eq]


inductive Phase where
  | needTerm
  | needReceipt
  | resolved (s : Status)
  deriving Repr, DecidableEq

structure Outcome where
  account : Point
  phase : Phase
  deriving DecidableEq

def evaluatePhase (m : Membership) (r : Rule) (h : History) : Phase :=
  let p := h.papers
  match h.term with
  | .unknown =>
    if p.early.any (Exact.earlier m h.course) then .resolved .stays else .needTerm
  | .established =>
    match assess m r h.course h.cut h.post p.early p.later with
    | some s => .resolved s
    | none => .needReceipt



def run (m : Membership) (r : Rule) (h : History) : Option Outcome :=
  (check h).map fun q => ⟨q,evaluatePhase m r h⟩

def Outcome.cover (o : Outcome) (v : OldReading) : Backup.Answer :=
  result v o.account (match o.phase with
    | .resolved s => Backup.value s
    | _ => none)

def Prior (m : Membership) (h : History) : Prop :=
  ∃ b ∈ h.papers.early, Exact.Prior m h.course b

def Approval (m : Membership) (r : Rule) (h : History) : Prop :=
  Approved m r h.course h.cut h.post h.papers.early h.papers.later

def Gap (r : Rule) (h : History) : Prop :=
  Missing r h.course h.cut h.post h.papers.later

def Past (r : Rule) (h : History) : Prop :=
  (start r.start h.course).day + h.course.notice.interval < h.cut.day




def Reason (m : Membership) (r : Rule) (h : History) (y : Phase) : Prop :=
  match h.term, y with
  | .unknown, .needTerm => ¬ Prior m h
  | .unknown, .resolved .stays => Prior m h
  | .established, .needReceipt => ¬ Approval m r h ∧ Gap r h
  | .established, .resolved .stays => Approval m r h
  | .established, .resolved .gone => ¬ Approval m r h ∧ ¬ Gap r h ∧ Past r h
  | .established, .resolved .waiting => ¬ Approval m r h ∧ ¬ Gap r h ∧ ¬ Past r h
  | _, _ => False

theorem phase_iff (m r h q y) (d : Domain h q) :
    evaluatePhase m r h = y ↔ Reason m r h y := by
  have o := d.2.1
  have c := d.2.2
  cases ht : h.term with
  | unknown =>
    cases y with
    | resolved s =>
      cases s <;> simp [evaluatePhase,ht,Reason,Prior,List.any_eq_true,Exact.earlier_iff]
      all_goals split <;> simp_all
    | _ =>
      simp [evaluatePhase,ht,Reason,Prior,List.any_eq_true,Exact.earlier_iff]
      all_goals split <;> simp_all
  | established =>
    let a := assess m r h.course h.cut h.post h.papers.early h.papers.later
    have yes (s : Status) : evaluatePhase m r h = .resolved s ↔ a = some s := by
      simp only [evaluatePhase,ht,a]
      cases assess m r h.course h.cut h.post h.papers.early h.papers.later <;> simp
    have missing : evaluatePhase m r h = .needReceipt ↔ a = none := by
      simp only [evaluatePhase,ht,a]
      cases assess m r h.course h.cut h.post h.papers.early h.papers.later <;> simp
    cases y with
    | needTerm =>
      simp only [evaluatePhase,ht,Reason]
      split <;> simp
    | needReceipt =>
      rw [missing,Reason,ht]
      exact unresolved_iff _ _ _ _ _ _ _ o c
    | resolved s =>
      rw [yes]
      dsimp only [a]
      rw [assess_iff]
      cases s <;> simp [Grounds,o,c,Reason,ht,Approval,Gap,Past]

theorem run_iff (m r h q y) :
    run m r h = some ⟨q,y⟩ ↔ Domain h q ∧ Reason m r h y := by
  simp only [run,Option.map_eq_some',Outcome.mk.injEq,check_iff]
  constructor
  · rintro ⟨_,d,rfl,e⟩
    exact ⟨d,(phase_iff _ _ _ _ _ d).mp e⟩
  rintro ⟨d,e⟩
  exact ⟨q,d,rfl,(phase_iff _ _ _ _ _ d).mpr e⟩

theorem outside_iff (m r h) : run m r h = none ↔ ¬ ∃ q, Domain h q := by
  simp only [run,← check_iff]
  cases check h <;> simp

theorem at_account (m r h q) (d : Domain h q) :
    run m r h = some ⟨q,evaluatePhase m r h⟩ := by
  rw [run,(check_iff ..).mpr d]
  rfl

theorem unknown_independent (m r) (h : History) (n) :
    run m r ((h.withTerm (some n)).withTerm none) = run m r (h.withTerm none) := by
  rfl



def project (v : OldReading) (o : Outcome) : Option Backup.Answer :=
  match o.phase with
  | .resolved _ => some (o.cover v)
  | _ => none

theorem agrees (m r v h q) (d : Domain h q) (t : h.term = .established) :
    (run m r h).bind (project v) = review m r v h.file h.papers h.receipts := by
  rw [at_account _ _ _ _ d,at_point _ _ _ _ _ _ _ d.1]
  simp only [Option.bind,project,evaluatePhase,t,History.course,History.cut,History.post]
  cases assess m r h.papers.course h.file.atTime (mail h.file h.receipts)
    h.papers.early h.papers.later <;> rfl


theorem conservative (m r v) (h : History) (t : h.term = .established) :
    (run m r h).bind (project v) = review m r v h.file h.papers h.receipts := by
  by_cases good : ∃ q, Domain h q
  · obtain ⟨q,d⟩ := good
    exact agrees m r v h q d t
  rw [(outside_iff ..).mpr good]
  cases e : review m r v h.file h.papers h.receipts with
  | none => rfl
  | some z =>
    obtain ⟨q,_,a,c,_⟩ := (review_iff ..).mp e
    exact (good ⟨q,a,c.1,c.2.1⟩).elim

theorem needTerm_iff (m r h q) :
    run m r h = some ⟨q,.needTerm⟩ ↔
      Domain h q ∧ h.term = .unknown ∧ ¬ Prior m h := by
  rw [run_iff]
  cases t : h.term <;> simp [Reason,t]

theorem expired_iff (m r h q) :
    run m r h = some ⟨q,.resolved .gone⟩ ↔
      Domain h q ∧ h.term = .established ∧ ¬ Approval m r h ∧ ¬ Gap r h ∧ Past r h := by
  rw [run_iff]
  cases t : h.term <;> simp [Reason,t]




theorem journal (m r h q y) (ok : run m r h = some ⟨q,y⟩) :
    ∃ s d, Backup.current h.file = .ok (s,d) ∧ d.finding = .transferred ∧
      d.effective = some q.changed ∧ q.changed = Cession.Archive.clock h.course.transfer ∧
      q.balance = h.file.record.debt.claim.quantity - s.account.received ∧
      q.limit = bound h.file.security q.balance := by
  obtain ⟨⟨v,_,here,_⟩,_⟩ := ((run_iff ..).mp ok).1
  obtain ⟨s,d,_,a,e,f,_,_,_,_,_,b,k⟩ := v
  obtain ⟨_,_,_,_,_,time,_⟩ := here
  exact ⟨s,d,a,f,e,time.symm,b,k⟩

theorem limit_formula (m r h q y) (ok : run m r h = some ⟨q,y⟩)
    (k : Nat) (cap : h.file.security.instrument.principalLimit = some k) :
    q.limit = min q.balance k ∧ q.limit ≤ q.balance ∧ q.limit ≤ k := by
  obtain ⟨_,_,_,_,_,_,_,e⟩ := journal _ _ _ _ _ ok
  rw [e]
  exact ⟨by simp [bound,cap],(Backup.balance h.file.security q.balance).1,(Backup.balance h.file.security q.balance).2.1 _ cap⟩



theorem positive_iff (m r v h n) (pos : 0 < n) :
    (∃ o, run m r h = some o ∧ (o.cover v).maximum = some n) ↔
      ∃ q, Domain h q ∧ q.limit = n ∧
        ((q.old = true ∧ v = .byPerson) ∨
          (h.term = .unknown ∧ Prior m h) ∨ (h.term = .established ∧ Approval m r h)) := by
  have eq (q : Point) (y : Phase) :
      (Outcome.mk q y |>.cover v).maximum = some n ↔
      q.limit = n ∧ ((q.old = true ∧ v = .byPerson) ∨ y = .resolved .stays) := by
    rw [Outcome.cover,sameLimit _ _ _ n pos]
    cases y with
    | resolved s => cases s <;> simp [Backup.value]
    | _ => simp
  have yes (q) (a : Domain h q) :
      evaluatePhase m r h = .resolved .stays ↔
        (h.term = .unknown ∧ Prior m h) ∨ (h.term = .established ∧ Approval m r h) := by
    rw [phase_iff _ _ _ _ _ a]
    cases t : h.term <;> simp [Reason,t]
  constructor
  · rintro ⟨⟨q,y⟩,u,k⟩
    have d := ((run_iff ..).mp u).1
    rw [at_account _ _ _ _ d,Option.some.injEq,Outcome.mk.injEq] at u
    rw [← u.2,eq,yes q d] at k
    exact ⟨q,d,k⟩
  rintro ⟨q,d,k⟩
  exact ⟨_,at_account _ _ _ _ d,by rw [eq,yes q d]; exact k⟩

end Dogma.SuretyNoticePart
