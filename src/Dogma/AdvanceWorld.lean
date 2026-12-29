import Dogma.PostOrderQuote


set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Cession.Cost.Advance.World
open PostOrder (chargeLine check Sound ask Can filedHere)

def item (h : World) : Slot → Line
  | .wire => chargeLine h.limit h.file
  | .other => line h.file .other

def valid (h : World) : Slot → Moment → Bool
  | .wire => check h.limit h.file
  | .other => audit h.file

def InOrder (h : World) : Slot → Moment → Prop
  | .wire => Sound h.limit h.file
  | .other => Admissible h.file

theorem valid_iff (h i t) : valid h i t = true ↔ InOrder h i t := by
  cases i
  · exact PostOrder.check_iff ..
  · exact audit_iff ..

def figure (h : World) (v : Reading) (i : Slot) (t : Moment) (s : Stage) :=
  let l := item h i
  let x := h.file
  if valid h i t then
    (amountAt v h.limit (facts x) l t s).map (settle (facts x) l.key t x.log)
  else none

def view (h : World) (v : Reading) (i : Slot) (t : Moment) : Position :=
  let l := item h i
  let f := facts h.file
  ⟨source v f t,h.file.acceptedExpense,estimate f l t,confirmed f l t,
    if valid h i t then some (received f l.key t h.file.log) else none,
    figure h v i t .advance,figure h v i t .incurred⟩

def question (h : World) (q : Question) :=
  if valid h q.slot q.time then
    some ((figure h q.reading q.slot q.time q.ask.stage).any fun z =>
      addressed (item h q.slot).key z q.ask)
  else none

def Right (h : World) (q : Question) :=
  let x := h.file
  let l := item h q.slot
  let f := facts x
  InOrder h q.slot q.time ∧ ∃ n, BasisFor q.reading h.limit f l q.time q.ask.stage n ∧
    PartiesFor f.event.move f.unit q.ask ∧ 0 < q.ask.units ∧
    ∃ paid, Accounts f l.key q.time x.log paid ∧ paid + q.ask.units ≤ n

theorem figure_iff (h v i t s z) : figure h v i t s = some z ↔
    InOrder h i t ∧ ∃ n, BasisFor v h.limit (facts h.file) (item h i) t s n ∧
      Reconciled (facts h.file) (item h i).key t h.file.log n z := by
  simp only [figure,← valid_iff,← amount_iff,← settle_iff]
  cases valid h i t <;> simp [Option.map_eq_some']

theorem wire (h v t q) : question h ⟨v,.wire,t,q⟩ = ask v h.limit h.file t q := by
  simp only [question,figure,valid,item,ask]
  cases check h.limit h.file t <;>
    cases amountAt v h.limit (facts h.file) (chargeLine h.limit h.file) t q.stage <;> rfl

theorem separate (h v t q) :
    question h ⟨v,.other,t,q⟩ = may v h.limit h.file .other t q := rfl

theorem yes (h q) : question h q = some true ↔ Right h q := by
  rcases q with ⟨v,_|_,t,q⟩
  · rw [wire]
    exact PostOrder.ask_iff ..
  rw [separate]
  exact may_iff ..

theorem order (h q) : (question h q).isSome = true ↔ InOrder h q.slot q.time := by
  simp only [question,←valid_iff]
  cases valid h q.slot q.time <;> simp

theorem reports (h q b) : question h q = some b ↔
    InOrder h q.slot q.time ∧ (Right h q ↔ b = true) := by
  rw [← order h q,← yes]
  cases question h q with
  | none => simp
  | some z => cases z <;> cases b <;> decide

def filing (h : World) (q : Question) (t : Moment) (e : Row) :=
  valid h q.slot t && q.time == e.time &&
    presented h.file q.slot t e q.ask && question h q == some true

theorem filing_iff (h q t e) : filing h q t e = true ↔
    InOrder h q.slot t ∧ q.time = e.time ∧ e ∈ h.file.log ∧ e.time.through t = true ∧
    e.deal = h.file.bank.placement.m.deal ∧ e.what.sale = h.file.bank.placement.m ∧
    e.what.line = (line h.file q.slot).key ∧ e.what.act = .request q.ask ∧ Right h q := by
  simp [filing,valid_iff,presented_iff,yes,and_assoc]

theorem bankFiling (h v t) (e : Row) (q) :
    filing h ⟨v,.wire,e.time,q⟩ t e = filedHere v h.limit h.file t e q := by
  simp [filing,valid,filedHere,wire]


def Same (h : World) := chargeLine h.limit h.file = line h.file .wire

theorem instruction (x : File) : Same ⟨.instruction,x⟩ := PostOrder.narrow x
theorem sameItem {h} (a : Same h) (i) : item h i = line h.file i := by
  cases i
  · exact a
  · rfl

theorem sameCheck {h} (a : Same h) (i t) : valid h i t = audit h.file t := by
  cases i with
  | other => rfl
  | wire =>
    apply Bool.eq_iff_iff.mpr
    rw [valid_iff,audit_iff]
    change PostOrder.Sound h.limit h.file t ↔ _
    rw [PostOrder.Sound,show chargeLine h.limit h.file = line h.file .wire from a]
    exact ⟨And.left,fun g => ⟨g,fun e he => (g.2.2.2.2 e he).2.1⟩⟩

theorem sameFigure {h} (a : Same h) (v i t s) :
    figure h v i t s = balance v h.limit h.file i t s := by
  simp only [figure,balance,sameCheck a,sameItem a]

theorem sameView {h} (a : Same h) (v i t) :
    view h v i t = position v h.limit h.file i t := by
  simp only [view,position,sameCheck a,sameItem a,sameFigure a]

theorem sameQuestion {h} (a : Same h) (q) :
    question h q = may q.reading h.limit h.file q.slot q.time q.ask := by
  simp only [question,may,sameCheck a,sameItem a,sameFigure a]

theorem sameFiling {h} (a : Same h) (v i t) (e : Row) (q) :
    filing h ⟨v,i,e.time,q⟩ t e = filed v h.limit h.file i t e q := by
  simp [filing,filed,sameCheck a,sameQuestion a]

end Dogma.Cession.Cost.Advance.World
