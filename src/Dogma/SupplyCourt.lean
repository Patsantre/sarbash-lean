import Dogma.RefusalCases




set_option autoImplicit false
namespace Dogma.Redress.Release.Court
open Exchange.Batch

def exchange (o : Order) (xs : Entries) (t : Moment) :=
  (seen xs t).filter fun e => e.deal==o.lot.deal &&
    (e.what.forKey==o.lot.key || e.what.forKey==o.cash.key)

def fits (x : File) (e : Item Delivery) :=
  e.deal != x.main.deal ||
    ((e.what.forKey != x.fineId || (component x x.fineId x.fine).direct e) &&
      (e.what.forKey != x.lossId || (component x x.lossId x.separateLoss).direct e))




def paidBefore (o : Order) (xs : Entries) (t : Moment) :=
  (exchange o xs t).filter fun e => e.time.earlier t

def precondition (o : Order) (xs : Entries) (t : Moment) :=
  o.sequence != .advance ||
    (totals o (paidBefore o xs t) t).any fun z =>
      input o .buyer z t && z.paid==o.cash.units

theorem advanceCheck (o : Order) (xs t) (q : o.sequence=Sequence.advance) :
    precondition o xs t=true ↔
      ∃ z, totals o (paidBefore o xs t) t=some z ∧ o.due.earlier t=true ∧
        0<z.paid ∧ z.paid=o.cash.units := by
  cases r : totals o (paidBefore o xs t) t <;>
    simp [precondition,q,r,Option.any,payFirst _ _ _ q,and_assoc]
  exact fun _ _ k => .inr k

def coherent (o : Order) (xs : Entries) (s : Nature.Suit) (x : File) (t : Moment) :=
  x.main==o.lot && s.obligation==o.lot && s.due==o.due &&
  x.incident.debt==o.lot && x.incident.kind==Breach.missing &&
  o.due.through x.incident.event && Nature.alive s x.incident.event &&
  x.fineId != o.cash.key && x.lossId != o.cash.key &&
  valid x t (seen xs t) && (seen xs t).all (fits x) &&
  precondition o xs x.incident.event

theorem shared (o xs s x t) : coherent o xs s x t=true ↔
    x.main=o.lot ∧ s.obligation=o.lot ∧ s.due=o.due ∧
    x.incident.debt=o.lot ∧ x.incident.kind=.missing ∧
    o.due.through x.incident.event=true ∧ Nature.alive s x.incident.event=true ∧
    x.fineId≠o.cash.key ∧ x.lossId≠o.cash.key ∧
    Permitted x t (seen xs t) ∧ (∀ e ∈ seen xs t, fits x e=true) ∧
    precondition o xs x.incident.event=true := by
  simp [coherent,valid_iff,List.all_eq_true,and_assoc]

def unified (o : Order) (r : Exchange.Batch.Rule) (xs : Entries) (s : Nature.Suit)
    (x : File) (t : Moment) (a : Reading) (v : Direction) : Evidence :=
  if coherent o xs s x t then
    match sue .accepted o r (exchange o xs t) t {} (goodsClaim o o.lot.units) none with
    | none => .conflict
    | some pass => Evidence.conclude (released a v x t (seen xs t)).options fun settled =>
        !settled && Nature.admits Nature.Trials.reading s t && pass==Answer.pass
  else .conflict

theorem eligible (o r xs s x t a v) : (unified o r xs s x t a v).allows true=true ↔
    coherent o xs s x t=true ∧ (released a v x t (seen xs t)).allows false=true ∧
    Nature.Eligible Nature.Trials.reading s t ∧
    sue .accepted o r (exchange o xs t) t {} (goodsClaim o o.lot.units) none=some Answer.pass := by
  cases c : coherent o xs s x t with
  | false => simp [unified,c,Evidence.allows]
  | true =>
    cases h : sue .accepted o r (exchange o xs t) t {} (goodsClaim o o.lot.units) none with
    | none => simp [unified,c,h,Evidence.allows]
    | some z =>
      simp [unified,c,h,Evidence.conclude_iff,Evidence.option_iff,Nature.admits_iff,and_assoc]
      constructor
      · rintro ⟨_,g,rfl,p,w⟩
        exact ⟨g,p,w⟩
      · rintro ⟨g,p,w⟩
        exact ⟨false,g,rfl,p,w⟩

theorem differentAccounts (o xs s x t) (h : coherent o xs s x t=true)
    (e : Item Delivery) (m : e ∈ exchange o xs t) :
    ¬ Qualifies (component x x.fineId x.fine) e ∧
    ¬ Qualifies (component x x.lossId x.separateLoss) e := by
  obtain ⟨a,_,_,_,_,_,_,b,c,k,_⟩ := (shared ..).mp h
  have q := k.2.2.2.1
  have d := k.2.2.2.2.1
  rw [a] at q d
  have u := (List.mem_filter.mp m).2
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at u
  constructor
  · intro g
    have eq : e.what.forKey=x.fineId := g.2.1
    exact u.2.elim (fun w => q (w.symm.trans eq)) (fun w => b (eq.symm.trans w))
  · intro g
    have eq : e.what.forKey=x.lossId := g.2.1
    exact u.2.elim (fun w => d (w.symm.trans eq)) (fun w => c (eq.symm.trans w))

namespace Missing
open Exchange.Batch.Trials (sale cut record)
def order := sale 1 100
def suit := {Nature.Trials.claim order.lot with due:=order.due}
def file : File := ⟨order.lot,⟨order.lot,⟨2,1⟩,.missing⟩,.usual,11,12,1,3,6,.yes⟩
def received (k n pos : Nat) : Item Delivery := ⟨pos,7,⟨2,pos⟩,⟨k,0,1,.money 1,n⟩⟩
def history (n : Nat) := record 0 100 ++ [received 12 n 4]
def respond (xs : Entries) (a : Reading := .economic) (x := file) :=
  unified order {} xs suit x cut a .distinct

theorem compensation :
    respond (history 5)=.yes ∧ respond (history 6)=.no ∧
    respond (history 6) .both=.yes ∧
    respond (history 6 ++ [received 11 3 5]) .both=.no ∧
    respond (history 6) .economic {file with coverage:=.unknown}=.unknown ∧
    respond (history 5) .economic {file with coverage:=.unknown}=.yes ∧
    respond (record 0 99 ++ [received 12 5 4])=.no ∧
    respond (record 1 100 ++ [received 12 5 4])=.no ∧
    respond (record 0 100 ++ [{received 12 6 4 with deal:=9}])=.yes ∧
    respond (record 0 100 ++ [{received 12 6 4 with time:=⟨2,10⟩}])=.yes ∧
    respond (record 0 100 ++ [{received 12 6 4 with uid:=2}])=.conflict ∧
    respond (record 0 100 ++ [{received 12 6 4 with what:=⟨12,0,7,.money 1,6⟩}])=.conflict ∧
    respond (history 5) .economic {file with lossId:=8}=.conflict ∧
    respond (history 5) .economic {file with main:={order.lot with basis:=.guarantee}}=.conflict := by
  repeat' first | apply And.intro | rfl
def prepaid := {order with sequence:=.advance,awaitWhole:=true}
def advanceAt (pos : Nat) : Entries :=
  let paid : Item Delivery := ⟨20,7,⟨1,8⟩,⟨8,1,0,.money 1,99⟩⟩
  let rest : Item Delivery := ⟨21,7,⟨2,pos⟩,⟨8,1,0,.money 1,1⟩⟩
  if pos<2 then [paid,rest,received 12 6 2] else [paid,received 12 6 2,rest]

def decideAdvance (n : Nat) (v : Reading) :=
  unified prepaid {} (advanceAt n) suit file cut v .distinct

theorem paidFirst :
    decideAdvance 0 .economic=.no ∧ decideAdvance 0 .both=.yes ∧
    decideAdvance 1 .economic=.conflict ∧ decideAdvance 3 .economic=.conflict ∧
    decideAdvance 3 .both=.conflict ∧
    precondition prepaid (advanceAt 3) ⟨2,4⟩=true ∧
    precondition prepaid (advanceAt 0) ⟨2,0⟩=false ∧
    precondition prepaid [⟨20,7,⟨1,8⟩,⟨8,2,0,.money 1,100⟩⟩] ⟨2,1⟩=false := by
  repeat' first | apply And.intro | rfl
end Missing
end Dogma.Redress.Release.Court
