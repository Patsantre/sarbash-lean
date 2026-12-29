import Dogma.CostAdvanceFile
set_option autoImplicit false
namespace Dogma.Cession.Cost.Advance.PostOrder

open Bank.Price (Case plan forecast appliesTo)



def linked (u : Case) :=
  let x := u.placement
  let i := u.order
  let q := u.proposal
  (Bank.place x q.submitted).isSome && q.forOrder == i.id && i.id != x.m.id &&
    i.reference == x.m && i.payer == x.m.debtor && i.number == x.current &&
    decide (0 < i.amount ∧ i.amount ≤ x.bargain.quantity) &&
    x.m.date.through q.submitted && appliesTo x u.banks q.tariff i.ordered

theorem factor (u : Case) :
    plan u u.proposal.submitted = true ↔ linked u = true ∧
      u.proposal.submitted.earlier u.order.ordered = true := by
  have h : u.proposal.submitted.through u.proposal.submitted = true := by
    simp [Moment.through_iff]
  simp only [plan,linked,Bool.and_eq_true,h,and_true]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

def tariff (u : Case) : Quote :=
  ⟨u.proposal.forOrder,u.order.payer,u.proposal.submitted,forecast u⟩

def chargeLine (w : Limit) (x : File) : Line :=
  let l := line x .wire
  let u := x.bank
  let quote := if linked u && u.proposal.submitted.earlier (deadline l w)
               then some (tariff u) else none
  { l with quote }

theorem narrow (x : File) : chargeLine .instruction x = line x .wire := by
  simp only [chargeLine,line,deadline,wireQuote,Bool.and_eq_true,factor,tariff]

theorem broad (x t q) :
    estimate (facts x) (chargeLine .spending x) t = some q ↔
    linked x.bank = true ∧ x.bank.proposal.submitted.earlier x.spent = true ∧
    x.bank.proposal.submitted.through t = true ∧ q = tariff x.bank := by
  rw [estimate_iff]
  dsimp only [Estimated,chargeLine,line,deadline]
  simp only [Bool.and_eq_true]
  split
  · rename_i h
    have k := h.1
    simp only [linked,Bool.and_eq_true] at k
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,i⟩,_⟩,_⟩,p⟩,_⟩,_⟩,a⟩,_⟩ := k
    simp only [Option.some.injEq,h.1,h.2,true_and]
    constructor
    · rintro ⟨rfl,_,_,_,_,_,g⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨rfl,eq_of_beq i,eq_of_beq p,rfl,rfl,a,g⟩
  · rename_i h
    constructor
    · intro e; cases e.1
    · exact fun ⟨a,b,_⟩ => False.elim (h ⟨a,b⟩)


def check (w : Limit) (x : File) (t : Moment) :=
  audit x t && (visible x t).all (fun e => apart (chargeLine w x) e.time)

def Sound (w : Limit) (x : File) (t : Moment) :=
  Admissible x t ∧ ∀ e ∈ visible x t, Apart (chargeLine w x) e.time

theorem check_iff (w x t) : check w x t = true ↔ Sound w x t := by
  simp [check,Sound,audit_iff,List.all_eq_true,apart_iff]

def ask (v : Reading) (w : Limit) (x : File) (t : Moment) (q : Ask) :=
  let l := chargeLine w x
  let f := facts x
  if check w x t then
    some ((amountAt v w f l t q.stage).any fun n =>
      addressed l.key (settle f l.key t x.log n) q)
  else none

def Can (v : Reading) (w : Limit) (x : File) (t : Moment) (q : Ask) :=
  let f := facts x
  let l := chargeLine w x
  Sound w x t ∧ ∃ n, BasisFor v w f l t q.stage n ∧ PartiesFor f.event.move f.unit q ∧
    0 < q.units ∧ ∃ paid, Accounts f l.key t x.log paid ∧ paid + q.units ≤ n

theorem ask_iff (v w x t q) : ask v w x t q = some true ↔ Can v w x t q := by
  simp only [ask,Can,← check_iff,← amount_iff,← received_iff]
  cases check w x t with
  | false => simp
  | true =>
    cases h : amountAt v w (facts x) (chargeLine w x) t q.stage with
    | none => simp [Option.any]
    | some n =>
      have c := ((amount_iff ..).mp h).2.2.1
      simp [Option.any,cap_iff v _ _ _ _ _ _ c]

theorem unchanged (v x t q) :
    ask v .instruction x t q = may v .instruction x .wire t q := by
  have same : check .instruction x t = audit x t := by
    apply Bool.eq_iff_iff.mpr
    rw [check_iff,audit_iff,Sound,narrow]
    exact ⟨And.left,fun h => ⟨h,fun e he => (h.2.2.2.2 e he).2.1⟩⟩
  simp only [ask,same,narrow,may,balance]
  cases audit x t <;> cases amountAt v .instruction (facts x) (line x .wire) t q.stage <;> rfl

def filedHere (v : Reading) (w : Limit) (x : File) (t : Moment) (e : Row) (q : Ask) :=
  check w x t && presented x .wire t e q && ask v w x e.time q == some true

theorem filedHere_iff (v w x t e q) : filedHere v w x t e q = true ↔
    Sound w x t ∧ e ∈ x.log ∧ e.time.through t = true ∧ e.deal = x.bank.placement.m.deal ∧
    e.what.sale = x.bank.placement.m ∧ e.what.line = x.bank.order.id ∧
    e.what.act = .request q ∧ Can v w x e.time q := by
  simp [filedHere,check_iff,presented_iff,ask_iff,line,and_assoc]


theorem reconcile (v w x t u a n)
    (advance : amountAt v w (facts x) (chargeLine w x) t .advance = some a)
    (actual : amountAt v w (facts x) (chargeLine w x) u .incurred = some n) :
    t.earlier u = true ∧ amountAt v w (facts x) (chargeLine w x) u .advance = none ∧
    (settle (facts x) x.bank.order.id u x.log n).openSum =
      n - received (facts x) x.bank.order.id u x.log ∧
    (settle (facts x) x.bank.order.id u x.log n).excess =
      received (facts x) x.bank.order.id u x.log - n ∧
    ∀ q, addressed x.bank.order.id (settle (facts x) x.bank.order.id u x.log n) q = true →
      received (facts x) x.bank.order.id t x.log + q.units ≤ n :=
  rebase _ _ _ _ x.log _ _ _ _ advance actual

end Dogma.Cession.Cost.Advance.PostOrder
