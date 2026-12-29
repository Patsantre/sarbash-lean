import Dogma.ExpenseWhen
set_option autoImplicit false
namespace Dogma.Cession.Cost.Advance.Ongoing
open World (item valid InOrder valid_iff)



def useDate (d : DateRule) (v : Reading) (i : Slot) :=
  if v=.proposal ∧ i=.other then d else .whole

def base (d : DateRule) (h : World) (q : Question) :=
  amount (useDate d q.reading q.slot) q.reading h.limit
    (facts h.file) (item h q.slot) q.time q.ask.stage

def resolve (d : DateRule) (h : World) (q : Question) :=
  if valid h q.slot q.time then
    (base d h q).map (settle (facts h.file) (item h q.slot).key q.time h.file.log)
  else none

def ask (d : DateRule) (h : World) (q : Question) :=
  if valid h q.slot q.time then
    some ((resolve d h q).any fun z => addressed (item h q.slot).key z q.ask)
  else none

def Grounds (d : DateRule) (h : World) (q : Question) (n : Nat) :=
  Entitles (useDate d q.reading q.slot) q.reading h.limit
    (facts h.file) (item h q.slot) q.time q.ask.stage n

def Permit (d : DateRule) (h : World) (q : Question) :=
  InOrder h q.slot q.time ∧ ∃ n, Grounds d h q n ∧
    PartiesFor (facts h.file).event.move (facts h.file).unit q.ask ∧ 0 < q.ask.units ∧
    ∃ paid, Accounts (facts h.file) (item h q.slot).key q.time h.file.log paid ∧
      paid+q.ask.units ≤ n

theorem record_iff (d h q z) : resolve d h q=some z ↔
    InOrder h q.slot q.time ∧ ∃ n, Grounds d h q n ∧
    Reconciled (facts h.file) (item h q.slot).key q.time h.file.log n z := by
  simp only [resolve,base,Grounds,← valid_iff,← amount_iff,← settle_iff]
  cases valid h q.slot q.time <;> simp [Option.map_eq_some']

theorem ask_iff (d h q) : ask d h q=some true ↔ Permit d h q := by
  simp only [Permit,Grounds,ask,resolve,base,← amount_iff,← valid_iff,← received_iff]
  cases valid h q.slot q.time with
  | false => simp
  | true =>
    cases e : amount (useDate d q.reading q.slot) q.reading h.limit
        (facts h.file) (item h q.slot) q.time q.ask.stage with
    | none => simp [Option.any]
    | some n =>
      have c := ((amount_iff ..).mp e).2.2.1
      simp [Option.any,cap_iff q.reading _ _ _ _ _ _ c]

theorem uniform (d : DateRule) (h : World) (q : Question) (same : useDate d q.reading q.slot=.whole ∨
    (facts h.file).event.move.date.earlier (item h q.slot).start=true) :
    ask d h q=World.question h q := by
  have eq : base d h q=amountAt q.reading h.limit (facts h.file) (item h q.slot) q.time q.ask.stage := by
    unfold base
    cases v : useDate d q.reading q.slot with
    | whole => exact old ..
    | extra => exact lateStart _ _ _ _ _ _ (same.resolve_left (by simp [v]))
  simp only [ask,resolve,eq,World.question,World.figure]

theorem retained (d h q) (prior : World.question h q=some true) : ask d h q=some true := by
  rw [World.yes] at prior
  rw [ask_iff]
  obtain ⟨ok,n,hg,hp,hu,rest⟩ := prior
  refine ⟨ok,n,?_,hp,hu,rest⟩
  unfold Grounds
  rw [←amount_iff]
  rw [←Advance.amount_iff] at hg
  cases useDate d q.reading q.slot
  · rw [old]
    exact hg
  · exact intact _ _ _ _ _ _ _ hg

def filed (d : DateRule) (h : World) (q : Question) (t : Moment) (e : Row) :=
  valid h q.slot t && q.time == e.time &&
    presented h.file q.slot t e q.ask && ask d h q == some true

theorem filed_iff (d h q t e) : filed d h q t e = true ↔
    InOrder h q.slot t ∧ q.time = e.time ∧ e ∈ h.file.log ∧ e.time.through t = true ∧
    e.deal = h.file.bank.placement.m.deal ∧ e.what.sale = h.file.bank.placement.m ∧
    e.what.line = (line h.file q.slot).key ∧ e.what.act = .request q.ask ∧ Permit d h q := by
  simp [filed,valid_iff,presented_iff,ask_iff,and_assoc]

def consistentAnswers (d : DateRule) (h : World) (ps : List (Question × Bool)) :=
  ps.all fun e => ask d h e.1 == some e.2

theorem consistentAnswers_iff (d h ps) : consistentAnswers d h ps=true ↔
    ∀ e ∈ ps, InOrder h e.1.slot e.1.time ∧ (Permit d h e.1 ↔ e.2=true) := by
  have r (q : Question) (b : Bool) :
      ask d h q=some b ↔ InOrder h q.slot q.time ∧ (Permit d h q ↔ b=true) := by
    rw [←valid_iff,←ask_iff]
    unfold ask
    cases valid h q.slot q.time <;> cases b <;> simp
  simp [consistentAnswers,List.all_eq_true,r]

end Dogma.Cession.Cost.Advance.Ongoing
