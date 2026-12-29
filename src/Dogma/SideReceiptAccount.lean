import Dogma.SideReceipt
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 8000000
namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)

def independent (d : Dossier) (u : Side) (a : Answer) :=
  (a.own.any fun l => l.source == u.label.source && l.refunded == 0 &&
    decide (DerivedReturn.amount u.receipt ≤ l.remaining)) &&
  a.entries.all (fun x => x.source != u.label.source && x.source != u.label.payment) &&
  d.prior.payouts.all (fun p => p.id != u.label.payment && p.source != u.label.source) &&
  d.book.rows.all (fun p => p.wire.id != u.label.payment && p.wire.source != u.label.source)

def ApartFrom (d : Dossier) (u : Side) (a : Answer) :=
  (∃ l ∈ a.own, l.source=u.label.source ∧ l.refunded=0 ∧
    DerivedReturn.amount u.receipt ≤ l.remaining) ∧
  (∀ x ∈ a.entries, x.source≠u.label.source ∧ x.source≠u.label.payment) ∧
  (∀ p ∈ d.prior.payouts, p.id≠u.label.payment ∧ p.source≠u.label.source) ∧
  (∀ p ∈ d.book.rows, p.wire.id≠u.label.payment ∧ p.wire.source≠u.label.source)

theorem independent_iff (d u a) : independent d u a=true ↔ ApartFrom d u a := by
  simp [independent,ApartFrom,List.any_eq_true,List.all_eq_true,and_assoc]




def alternatives (i : Request) (u : Side) :=
  ((inspect (portion i u.label.payment)).strictAnswers.filter
    (independent i.file u)).map Answer.entries

structure Report where
  original : Reply
  events : List Life.Event
  obstacle : Option Side
  separateAmounts : List (List Account)

def examine (i : Request) : Report :=
  ⟨inspect i,journal i.file,choose i,
   match choose i with | none => [] | some u => alternatives i u⟩

def Admissible (i : Request) (u : Side) (z : Integrated.Report) (v : Variant) :=
  let b := portion i u.label.payment
  SeparateIssue i u ∧
  (∃ t, Integrated.Recorded (actual b.file) t ∧ t.passes strict=true) ∧
  Valid b z v ∧ ApartFrom i.file u (display b.file z v)

theorem results (i u xs) :
    ((examine i).obstacle=some u ∧ xs ∈ (examine i).separateAmounts) ↔
    ∃ z v, Admissible i u z v ∧ (display (portion i u.label.payment).file z v).entries=xs := by
  constructor
  · rintro ⟨k,f⟩
    change choose i=some u at k
    simp only [examine,k,alternatives,List.mem_map,List.mem_filter,independent_iff] at f
    obtain ⟨a,⟨j,g⟩,rfl⟩ := f
    obtain ⟨t,z,v,h,rfl⟩ := (strict_iff ..).mp j
    exact ⟨z,v,⟨(choose_iff ..).mp k,t,h,g⟩,rfl⟩
  · rintro ⟨z,v,⟨d,t,h,g⟩,rfl⟩
    have k := (choose_iff ..).mpr d
    simp only [examine,k,alternatives,List.mem_map,List.mem_filter,independent_iff]
    exact ⟨True.intro,_,⟨(strict_iff ..).mpr ⟨t,z,v,h,rfl⟩,g⟩,rfl⟩

theorem claim_iff (i u j a c n r) :
    ((examine i).obstacle=some u ∧
      ∃ xs ∈ (examine i).separateAmounts, ∃ x ∈ xs, x.source=j ∧ x.decision=.due a c n r) ↔
    ∃ z v, Admissible i u z v ∧
      ∃ x ∈ (v.result (portion i u.label.payment).file).items,
        x.event.source=j ∧ Right (portion i u.label.payment).file v x a c n r := by
  constructor
  · rintro ⟨k,xs,g,x,h,s,p⟩
    obtain ⟨z,v,d,rfl⟩ := (results ..).mp ⟨k,g⟩
    obtain ⟨b,q,rfl⟩ := List.mem_map.mp h
    exact ⟨z,v,d,b,q,s,(due_iff d.2.2.1 q a c n r).mp p⟩
  · rintro ⟨z,v,d,x,q,s,j⟩
    obtain ⟨k,h⟩ := (results ..).mpr ⟨z,v,d,rfl⟩
    exact ⟨k,_,h,_,List.mem_map.mpr ⟨x,q,rfl⟩,s,(due_iff d.2.2.1 q a c n r).mpr j⟩

theorem limited (i u xs) (k : (examine i).obstacle=some u)
    (m : xs ∈ (examine i).separateAmounts) :
    (examine i).original.strictAnswers=[] ∧
    ((examine i).events.filter fun e => e.id==u.label.payment)=[u.receipt] ∧
    (∀ x ∈ xs, x.source≠u.label.source ∧ x.source≠u.label.payment) ∧
    (∀ p ∈ i.file.prior.payouts, p.id≠u.label.payment ∧ p.source≠u.label.source) ∧
    (∀ p ∈ i.file.book.rows, p.wire.id≠u.label.payment ∧ p.wire.source≠u.label.source) ∧
    back (portion i u.label.payment).file = back i.file ∧
    expense (portion i u.label.payment).file.book = expense i.file.book := by
  obtain ⟨_,_,d,rfl⟩ := (results ..).mp ⟨k,m⟩
  obtain ⟨t,_,_,j,_⟩ := delegate i u k
  obtain ⟨_,a,b,c⟩ := d.2.2.2
  exact ⟨t,j,a,b,c,rfl,rfl⟩

theorem bound {i u z v} (h : Admissible i u z v) :
    ∃ l, Source (portion i u.label.payment).file z l ∧ l.event.id=u.label.source ∧
      DerivedReturn.amount u.receipt ≤ l.amount-l.prior := by
  obtain ⟨l,m,s,e,a⟩ := h.2.2.2.1
  rcases l with ⟨k,cap,used,rest⟩
  obtain ⟨q,g,r,x,_,w⟩ := (balances_iff h.2.2.1 k cap used rest).mp m
  dsimp only at s e a
  refine ⟨q,g,r.trans s,Nat.le_trans a ?_⟩
  rw [← x,← w]; exact Nat.le_add_left _ _

end Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart
