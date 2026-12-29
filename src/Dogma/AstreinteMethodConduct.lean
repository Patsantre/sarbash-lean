import Dogma.AstreinteMethodLaw



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Method
open Preserve (Matter)
open Cut (Reading past Entry)
open Portion (Terms)



structure Filing where
  who : Person
  deal : Deal
  debt : Key
  lodged : Moment
  deriving Repr, DecidableEq

def exposure (w : Reading) (m : Matter) (s : Suit) (f : Option Filing) : Bool :=
  f.any fun x => x.who == m.i.debt.creditor && x.deal == m.i.debt.deal &&
    x.debt == m.i.debt.key && x.lodged.through m.t &&
    Cut.filed w {m with t := x.lodged} s x.lodged

def Applied (w : Reading) (m : Matter) (s : Suit) (x : Filing) :=
  x.who = m.i.debt.creditor ∧ x.deal = m.i.debt.deal ∧ x.debt = m.i.debt.key ∧
  x.lodged.through m.t = true ∧
  (∃ a, Cut.Unified (past {m with t := x.lodged}) none a ∧
    Cut.Linked a (Cut.suitAt s x.lodged) x.lodged) ∧
  Eligible w.policy (Cut.suitAt s x.lodged) x.lodged

theorem exposure_iff (w m s f) :
    exposure w m s f = true ↔ ∃ x, f = some x ∧ Applied w m s x := by
  cases f <;> simp [exposure,Option.any,Cut.filing,Applied,and_assoc]




def risk (w : Reading) (m : Matter) (r : Record) (f : Option Filing) (z : Report) :=
  exposure w m r.x.case.suit f && f.any (fun x => x.lodged.through r.x.case.date) &&
    decide (0 < z.answer.main.principal.openAmount)

def Risk (w : Reading) (m : Matter) (r : Record) (f : Option Filing) :=
  (∃ x, f = some x ∧ Applied w m r.x.case.suit x ∧ x.lodged.through r.x.case.date = true) ∧
  ∃ n, Received m.i.debt m.t (rows m r) n ∧ n < m.i.debt.units

theorem risk_iff {w p m r z} (h : run w p m r = some z) (f) :
    risk w m r f z = true ↔ Risk w m r f := by
  have sub (a b : Nat) : 0 < b - a ↔ a < b := by omega
  cases f <;> simp [risk,Risk,exposure_iff,Option.any,(account h).1,
    Dogma.balance,settle,sub,←received_iff,and_assoc]




structure Obstruction where
  number : Key
  deal : Deal
  debt : Key
  actor : Person
  occurred : Moment
  certified : Moment
  deriving Repr, DecidableEq

def relevant (m : Matter) (r : Record) (x : Obstruction) :=
  x.number == r.x.case.number && x.deal == m.i.debt.deal && x.debt == m.i.debt.key &&
  x.actor == m.i.debt.debtor && x.occurred.through x.certified &&
  x.certified.through m.t && finalAt r x.occurred &&
  decide (volume m.i.debt x.occurred (rows m r) < m.i.debt.units)

def During (m : Matter) (r : Record) (x : Obstruction) :=
  x.number = r.x.case.number ∧ x.deal = m.i.debt.deal ∧ x.debt = m.i.debt.key ∧
  x.actor = m.i.debt.debtor ∧ x.occurred.through x.certified = true ∧
  x.certified.through m.t = true ∧
  (∃ d, r.effective = some d ∧ d.through x.occurred = true) ∧
  ∃ n, Received m.i.debt x.occurred (rows m r) n ∧ n < m.i.debt.units

theorem relevant_iff (m r x) : relevant m r x = true ↔ During m r x := by
  simp [relevant,During,finality,←received_iff,and_assoc]

def proofOfEvasion (m : Matter) (r : Record) (xs : List Obstruction) : Evidence :=
  if xs.any (relevant m r) then .yes else .unknown

theorem proved (m r xs) :
    proofOfEvasion m r xs = .yes ↔ ∃ x ∈ xs, During m r x := by
  simp [proofOfEvasion,List.any_eq_true,relevant_iff]

theorem unproved (m r xs) :
    proofOfEvasion m r xs = .unknown ↔ ∀ x ∈ xs, ¬ During m r x := by
  simp [proofOfEvasion,List.any_eq_true,relevant_iff]


theorem beforeCompletion {w p m r z xs} (h : run w p m r = some z)
    (g : proofOfEvasion m r xs = .yes) :
    ∃ x ∈ xs, During m r x ∧ ∀ d, z.answer.main.completed = some d →
      x.occurred.earlier d = true := by
  obtain ⟨x,i,k⟩ := (proved ..).mp g
  refine ⟨x,i,k,?_⟩
  intro d c
  obtain ⟨n,j,lt⟩ := k.2.2.2.2.2.2.2
  obtain ⟨v,y,le⟩ := ((dates h).2.1 d |>.mp c).1
  apply Classical.byContradiction
  intro bad
  have t : d.through x.occurred = true := by
    rw [Moment.through_iff]
    rw [Moment.before_iff] at bad
    omega
  have a := cut_monotone m.i.debt (rows m r) _ _ t
  rw [(received_iff ..).mpr y,(received_iff ..).mpr j] at a
  omega

structure Assessment where
  book : Report
  atRisk : Bool
  evasion : Evidence
  deriving Repr, DecidableEq

def assess (w : Reading) (p : Terms) (m : Matter) (r : Record)
    (f : Option Filing) (xs : List Obstruction) :=
  (run w p m r).map fun z => Assessment.mk z (risk w m r f z) (proofOfEvasion m r xs)

def Describes (w : Reading) (p : Terms) (m : Matter) (r : Record)
    (f : Option Filing) (xs : List Obstruction) (a : Assessment) :=
  ReadingAt w p (past m) (Cut.view r m.t) a.book ∧
  (a.atRisk = true ↔ Risk w m r f) ∧
  ((a.evasion = .yes ∧ ∃ x ∈ xs, During m r x) ∨
    (a.evasion = .unknown ∧ ∀ x ∈ xs, ¬ During m r x))

theorem assessment (w p m r f xs a) :
    assess w p m r f xs = some a ↔ Describes w p m r f xs a := by
  obtain ⟨z,t,e⟩ := a
  have fact : proofOfEvasion m r xs = e ↔
      (e = .yes ∧ ∃ x ∈ xs, During m r x) ∨ (e = .unknown ∧ ∀ x ∈ xs, ¬ During m r x) := by
    rw [←proved,←unproved]
    unfold proofOfEvasion
    split <;> simp [eq_comm]
  have flag (b : Bool) : (t = true ↔ b = true) ↔ b = t := by cases t <;> cases b <;> decide
  cases h : run w p m r with
  | none => simp [assess,h,Describes,←result]
  | some u =>
    simp only [assess,h,Option.map,Option.some.injEq,Assessment.mk.injEq,Describes,
      ←result,←fact]
    apply and_congr_right
    rintro rfl
    rw [←risk_iff h,flag]



theorem alternatives {w p m r z f xs} (h : run w p m r = some z) (k : Risk w m r f)
    (no : ∀ x ∈ xs, ¬ During m r x) :
    ∃ a, assess w p m r f xs = some a ∧ a.book = z ∧ a.atRisk = true ∧
      a.evasion ≠ .yes ∧ true ∈ a.evasion.options ∧ false ∈ a.evasion.options := by
  exact ⟨⟨z,true,.unknown⟩,by simp [assess,h,(risk_iff h f).mpr k,(unproved ..).mpr no],
    rfl,rfl,by simp,by rw [Evidence.option_iff]; rfl,by rw [Evidence.option_iff]; rfl⟩



theorem independent {w p m r z} (h : run w p m r = some z)
    (dueNow : z.answer.main.mustPay = true) (f : Option Filing) :
    let exposed := risk w m r f z
    assess w p m r f [] = some ⟨z,exposed,.unknown⟩ ∧
    ∃ doc, assess w p m r f [doc] = some ⟨z,exposed,.yes⟩ := by
  obtain ⟨eff,openDebt⟩ := (conduct h).2.1.mp dueNow
  let x : Obstruction := ⟨r.x.case.number,m.i.debt.deal,m.i.debt.key,m.i.debt.debtor,m.t,m.t⟩
  have pos : volume m.i.debt m.t (rows m r) < m.i.debt.units := by
    rw [(account h).1] at openDebt
    simp only [Dogma.balance,settle] at openDebt
    omega
  have a : During m r x := ⟨rfl,rfl,rfl,rfl,Cut.reflTime _,Cut.reflTime _,eff,
    _,(received_iff ..).mp rfl,pos⟩
  have y := (proved m r [x]).mpr ⟨x,List.mem_cons_self ..,a⟩
  exact ⟨by rw [assess,h]; rfl, x, by rw [assess,h,y]; rfl⟩

theorem authority {w p m r z} (h : run w p m r = some z) :
    let s := (Cut.view r m.t).x.case.suit
    Eligible w.policy s r.x.case.date ∧ accepts w.policy s r.x.case.date .force = false ∧
    (0 < r.award → Applies (Cut.view r m.t).x.case ∧
      r.x.case.route = .creditor m.i.debt.creditor ∧
      (Foreign.money m.i.debt.object = true → w.moneyFee = true)) := by
  have v := (facts h).1
  obtain ⟨i,j,k⟩ := Cut.permitted _ _ _ v.court
  refine ⟨i,j,?_⟩
  intro n
  obtain ⟨a,b⟩ := k n
  have link : (Cut.view r m.t).x.case.suit.obligation = m.i.debt := v.link.1
  have who := a.2.1
  rw [link] at who b
  exact ⟨a,who,b⟩



theorem single {w p m r z} (h : run w p m r = some z)
    (t : tangible m.i.debt.object = true) (e : Entry) (i : e ∈ rows m r) :
    let d := (Cut.view r m.t).delivered.map Receipt.mode
    let n := m.i.debt.units
    let s := z.answer.main
    s.principal = ⟨n,0,0⟩ ∧ s.completed = some e.time ∧ s.capped = some e.time ∧
    s.voluntary = (if d == some .voluntary then n else 0) ∧
    s.enforced = (if d == some .enforced then n else 0) ∧
    z.unknown = (if d.isNone then n else 0) := by
  obtain ⟨v,s,_,_,u⟩ := facts h
  have tg : tangible (past m).i.debt.object = true := t
  have a : item (past m) (Cut.view r m.t) = some e := by
    simpa only [rows,sheet,tg,if_true,Cut.member] using i
  obtain ⟨_,q,n,_⟩ := v.original.2.2.2.2.2 e a
  have good : m.i.debt.direct e = true := (direct_iff ..).mpr q
  have num : e.what.units = m.i.debt.units := n
  have first : Portion.target (ways p m r) m.i.debt ≤ m.i.debt.units := by
    cases b : (ways p m r).basis <;> simp [Portion.target,b]
    exact v.positive
  have seen := visible m r e i
  let b := sheet (past m) (Cut.view r m.t)
  have xs : b.cash = [e] := by simp [b,sheet,tg,a]
  have be : b.i = m.i := rfl
  have bt : b.t = m.t := rfl
  dsimp only [b] at xs be bt
  have k : (ways p m r).mode e = (Cut.view r m.t).delivered.map Receipt.mode := by
    simp [ways,evidence,tg]
  dsimp only
  rw [←s,←u]
  simp only [Portion.status,Dogma.balance,Portion.byMode,unknownRows,rows,xs,be,bt,
    Portion.cross,good,if_true,num,Nat.le_refl,first,List.filter,k,volume,seen]
  cases d : (Cut.view r m.t).delivered.map Receipt.mode with
  | none => simp [settle,volume,seen,good,num]
  | some mode => cases mode <;> simp [settle,volume,seen,good,num]

namespace Archive
open Revision
open Portion.Archive (Opened Same)



def applyTo (q : Integrated.Request) (o : Opened) (w : Reading) (p : Terms)
    (m : Matter) (r : Record) (f : Option Filing) (xs : List Obstruction) :=
  (Integrated.evaluate q Integrated.strict).map fun z =>
    (z, if Foreign.money m.i.debt.object && Portion.Archive.same q z o m r then assess w p m r f xs else none)

theorem linked (q o w p m r f xs z a) :
    applyTo q o w p m r f xs = .ok (z,some a) ↔
    (Integrated.Recorded q z ∧ z.passes Integrated.strict = true) ∧
    ((∃ k, m.i.debt.object = .money k) ∧ Same q z o m r) ∧ Describes w p m r f xs a := by
  rw [←Integrated.graph,←Foreign.money_iff,←Portion.Archive.same_iff,←Bool.and_eq_true,←assessment]
  cases h : Integrated.evaluate q Integrated.strict with
  | error e => simp [applyTo,h,Except.map]
  | ok u =>
    simp only [applyTo,h,Except.map,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,k⟩
      split at k
      · next g => exact ⟨rfl,g,k⟩
      · contradiction
    · rintro ⟨rfl,g,k⟩
      rw [if_pos g]
      exact ⟨rfl,k⟩

end Archive
end Dogma.Redress.Nature.Choice.Act.Method
