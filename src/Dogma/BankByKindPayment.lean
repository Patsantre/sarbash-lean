import Dogma.BankByKindRules

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Dogma.Guarantee.BankByKind.Case
open Guarantee.Call Guarantee.Review Guarantee.Ledger Guarantee.Settlement
open Guarantee.Unified (DeliveryBook)





def book (c : Case) (e : Item Payment) : Option DeliveryBook :=
  if c.pending=[] then
    deliveries c.file c.request e c.cut c.feed c.flags c.risk false
  else none


def Issued (c : Case) : Prop :=
  let t := point c.request.main.sent
  c.file.original.issued.day ≤ c.file.original.last ∧
    ∃ d, c.file.dispatched=some d ∧ d.since=c.file.since ∧
      d.text=c.file.original ∧ d.filing=c.file.terms ∧ Intake.Left d t ∧
      Intake.openWindow (some (Intake.inspect (Intake.original d)
        (Intake.chronology d silent t) t))=true



def Facts (c : Case) (e : Item Payment) (n : Nat) : Prop :=
  c.Suitable ∧ c.Issued ∧ Calculates c.feed e.time.day c.file.original.quantity n ∧
    Unified.fullFile (view c.file n) c.request=true ∧
    Unified.External (view c.file n) c.request e c.cut

def Columns (c : Case) (e : Item Payment) (n : Nat) (z : DeliveryBook) : Prop :=
  z.subject=c.asset ∧ z.received=e.what.units ∧ z.limitLeft+z.received=n ∧
  z.claimLeft+z.received=c.request.requested ∧
  z.settlement=Unified.covered c.risk false c.asset e.what.units

theorem linked {c : Case} {e : Item Payment} {n : Nat} (h : c.Facts e n) :
    c.request.subject=c.asset ∧ transfer c.file c.request e c.cut=true ∧
    e.what.asset=c.asset ∧ e.what.units ≤ c.request.requested ∧ c.request.requested ≤ n := by
  obtain ⟨_,_,_,_,s,cap,_,_,_,id,g,b,a,v,i,t,d,p,l,_⟩ := h.2.2.2.2
  exact ⟨s,(transfer_iff ..).mpr ⟨id,g,b,a,v,i,t,d,p⟩,a,l,cap⟩

theorem columns_iff {c : Case} {e : Item Payment} {n : Nat} (h : c.Facts e n)
    (z : DeliveryBook) :
    c.Columns e n z ↔ z=⟨e.what.asset,e.what.units,n-e.what.units,
      c.request.requested-e.what.units,Unified.covered c.risk false e.what.asset e.what.units⟩ := by
  obtain ⟨_,_,a,paid,limit⟩ := linked h
  rw [a]
  constructor
  · cases z with
    | mk item units left owing cover =>
      intro h
      obtain ⟨rfl,rfl,p,q,rfl⟩ := h
      dsimp only at p q
      simp only [DeliveryBook.mk.injEq,eq_self_iff_true,true_and,and_true]
      omega
  · rintro rfl
    exact ⟨rfl,rfl,Nat.sub_add_cancel (Nat.le_trans paid limit),Nat.sub_add_cancel paid,rfl⟩

theorem book_iff (c : Case) (e : Item Payment) (z : DeliveryBook) :
    c.book e=some z ↔ ∃ n, c.Facts e n ∧ c.Columns e n z := by
  have success : c.book e=some z ↔ c.pending=[] ∧
      deliveries c.file c.request e c.cut c.feed c.flags c.risk false=some z := by
    unfold book
    split <;> simp_all
  rw [success,statements,issued_iff]
  constructor
  · rintro ⟨ready,_,d,dates,n,got,summary⟩
    obtain ⟨file,ext,_,out⟩ := (Unified.summary_iff ..).mp summary
    have h : c.Facts e n :=
      ⟨(suitable_iff ..).mp ready,⟨dates,d⟩,(calculates ..).mp got,file,ext⟩
    exact ⟨n,h,(columns_iff h z).mpr out⟩
  · rintro ⟨n,h,col⟩
    obtain ⟨asked,t,_⟩ := linked h
    have out := (columns_iff h z).mp col
    obtain ⟨ok,⟨dates,d⟩,got,file,ext⟩ := h
    have ready := (suitable_iff ..).mpr ok
    refine ⟨ready,t,d,dates,n,(calculates ..).mpr got,
      (Unified.summary_iff ..).mpr ⟨file,ext,?_,out⟩⟩
    intro k mem
    exact (legacy ..).mpr ⟨asked,(ready_iff ..).mp ready (.aspect k)
      (Joint.append.mpr (.inr (List.mem_map.mpr ⟨k,mem,rfl⟩)))⟩



theorem none_iff (c : Case) (e : Item Payment) :
    c.book e=none ↔ ¬ ∃ n, c.Facts e n := by
  constructor
  · rintro empty ⟨n,h⟩
    have positive := (book_iff c e _).mpr ⟨n,h,(columns_iff h _).mpr rfl⟩
    rw [empty] at positive
    contradiction
  · intro no
    cases k : c.book e with
    | none => rfl
    | some z =>
      obtain ⟨n,h,_⟩ := (book_iff ..).mp k
      exact (no ⟨n,h⟩).elim

theorem identity {c : Case} {e : Item Payment} {z : DeliveryBook} (h : c.book e=some z) :
    ∃ d, c.file.dispatched=some d ∧ d.text=c.file.original ∧ d.filing=c.file.terms ∧
      c.request.main.guarantee=d.text.id ∧ c.request.main.fromParty=d.text.parties.named ∧
      c.request.main.toParty=d.text.parties.guarantor ∧ c.request.subject=d.text.object ∧
      e.deal=d.text.id ∧ e.what.call=c.request.main.demand ∧
      e.what.guarantor=d.text.parties.guarantor ∧ e.what.beneficiary=d.text.parties.named ∧
      e.what.asset=d.text.object ∧ e.what.received=true ∧ 0<e.what.units ∧
      submitted d.text d.filing c.request c.file.filed=true ∧
      Determined c.feed e.time.day d.text.quantity (z.limitLeft+z.received) := by
  obtain ⟨n,f,⟨_,_,amount,_⟩⟩ := (book_iff ..).mp h
  obtain ⟨_,_,p,_,a,_,_,_,_,id,g,b,item,received,_,_,u,pos,_,s,_⟩ := f.2.2.2.2
  obtain ⟨i,v,w,_⟩ := (form_iff ..).mp p
  obtain ⟨_,d,found,_,text,filing,_⟩ := f.2.1
  refine ⟨d,found,text,filing,?_⟩
  rw [text,filing,amount]
  exact ⟨i,v,w,a,id,u,g,b,item,received,pos,s,determined _ _ _ _ f.2.2.1⟩

theorem originalLimit {c : Case} {e : Item Payment} {z : DeliveryBook}
    (h : c.book e=some z) :
    c.limitAt e.time.day=some (some (z.limitLeft+z.received)) := by
  obtain ⟨n,f,_,_,size,_⟩ := (book_iff ..).mp h
  rw [size,limit_iff]
  exact ⟨f.1.imp_right (fun u => u.2.2.1),f.2.2.1⟩



def paidInFull (c : Case) (e : Item Payment) : Option Bool :=
  if c.mode .paymentEnd=.ordinary ∧ e.time.day ≤ c.file.original.last then
    (c.book e).map fun z =>
      End.reason .term ⟨z.limitLeft == 0,false,false,false,false,false,false⟩ .paid
  else none

theorem paid_iff (c : Case) (e : Item Payment) :
    c.paidInFull e=some true ↔
      e.time.day ≤ c.file.original.last ∧ c.Facts e e.what.units := by
  have positive : c.paidInFull e=some true ↔
      (c.mode .paymentEnd=.ordinary ∧ e.time.day ≤ c.file.original.last) ∧
        ∃ z, c.book e=some z ∧ z.limitLeft=0 := by
    unfold paidInFull
    split
    · next h => simp [h,Option.map_eq_some',End.reason]
    · next h => simp [h]
  rw [positive]
  constructor
  · rintro ⟨⟨_,t⟩,z,b,full⟩
    obtain ⟨n,f,_,u,g,_⟩ := (book_iff ..).mp b
    rw [full,Nat.zero_add,u] at g
    exact ⟨t,g.symm ▸ f⟩
  · rintro ⟨t,h⟩
    have m := (ready_iff ..).mp ((suitable_iff ..).mpr h.1) (.aspect .supply) (by decide)
    refine ⟨⟨(direct_iff ..).mpr m,t⟩,_,(book_iff ..).mpr
      ⟨_,h,(columns_iff h _).mpr rfl⟩,Nat.sub_self _⟩



theorem coverage {c : Case} {e : Item Payment} {z : DeliveryBook} (h : c.book e=some z) :
    (∀ k n, z.settlement=.amount k n ↔
      c.risk≠.insurance ∧ c.asset=.money k ∧ e.what.units=n) ∧
    (z.settlement=.excluded ↔ c.risk=.insurance) ∧
    (z.settlement=.adaptation ↔ c.risk≠.insurance ∧ c.mode .reimbursement=.adapt) ∧
    (∀ a n, z.settlement≠.inKind a n) := by
  obtain ⟨_,_,_,_,_,_,settled⟩ := (book_iff ..).mp h
  rw [settled,c.cashRules.2,c.cashRules.1]
  refine ⟨fun _ _ => Unified.moneyOnly ..,?_⟩
  cases c.risk <;> cases c.asset <;> simp [Unified.monetary,Unified.covered,Recourse.credit]




structure Report where
  demandMatches : Bool
  paymentMatches : Bool
  recorded : Bool
  issued : Bool
  nominal : Option (Option Nat)
  obstacles : List (Operation × Mode)
  result : Option DeliveryBook
  paid : Option Bool

def report (c : Case) (e : Item Payment) : Report :=
  ⟨c.request.subject == c.asset, e.what.asset == c.asset,
    transfer c.file c.request e c.cut, issuedFor c.file c.request,
    c.limitAt e.time.day,
    c.pending.map (fun r => (r,c.mode r)),c.book e,c.paidInFull e⟩

theorem obstacle_iff (c : Case) (e : Item Payment) (r : Operation) (v : Mode) :
    (r,v) ∈ (c.report e).obstacles ↔ r ∈ steps ∧ c.mode r=v ∧ v≠.ordinary := by
  simp [report,List.mem_map,pending_iff,← direct_iff]
  constructor
  · rintro ⟨_,⟨m,n⟩,rfl,rfl⟩
    exact ⟨m,rfl,n⟩
  · rintro ⟨m,rfl,n⟩
    exact ⟨_,⟨m,n⟩,rfl,rfl⟩

theorem mismatch (c : Case) (e : Item Payment)
    (h : c.request.subject≠c.asset ∨ e.what.asset≠c.asset) :
    ((c.report e).demandMatches=false ∨ (c.report e).paymentMatches=false) ∧
    (c.report e).result=none ∧ (c.report e).paid=none := by
  have no : c.book e=none := by
    apply (none_iff ..).mpr
    rintro ⟨_,f⟩
    obtain ⟨a,_,b,_⟩ := linked f
    exact h.elim (· a) (· b)
  refine ⟨?_,no,?_⟩
  · rcases h with k | k <;> simp [report,k]
  · simp [report,paidInFull,no]

theorem blocked (c : Case) (e : Item Payment) (r : Operation) (hr : r ∈ steps)
    (h : c.mode r≠.ordinary) : c.book e=none := by
  apply (none_iff ..).mpr
  rintro ⟨_,f⟩
  exact h ((direct_iff ..).mpr ((ready_iff ..).mp ((suitable_iff ..).mpr f.1) r hr))




theorem projection (c : Case) :
    c.pending=[] ↔ ∀ k ∈ relevant, c.Direct (.aspect k) := by
  rw [ready_iff]
  cases h : Unified.monetary c.asset <;>
    simp [steps,relevant,Direct,Scheme.Direct,Scheme.needs,rules,h,requires,
      and_assoc,and_comm,and_left_comm]



theorem previous (c : Case) (e : Item Payment) (m : Aspect → Bool) (z : DeliveryBook)
    (known : Unified.monetary c.asset=false →
      ∀ k ∈ relevant, c.mode (.aspect k) = if m k then .ordinary else .adapt) :
    c.book e=some z ↔ deliveries c.file c.request e c.cut c.feed m c.risk false=some z := by
  have same (k : Aspect) (mem : k ∈ relevant) :
      applies c.asset c.request.subject k m=.ordinary ↔
        applies c.asset c.request.subject k c.flags=.ordinary := by
    rw [compatible_iff,compatible_iff]
    cases h : Unified.monetary c.asset with
    | true => simp [(Unified.currency ..).mp h]
    | false =>
      have eq : c.flags k=m k := by
        simp only [flags,known h k mem]
        cases m k <;> rfl
      rw [eq]
  have fixed : deliveries c.file c.request e c.cut c.feed m c.risk false=some z ↔
      deliveries c.file c.request e c.cut c.feed c.flags c.risk false=some z := by
    simp only [statements,Unified.summary_iff]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply exists_congr; intro n
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    exact and_congr (forall_congr' fun k => forall_congr' fun mem => same k mem) Iff.rfl
  rw [fixed]
  unfold book
  split
  · exact Iff.rfl
  · next no =>
    refine iff_of_false (by simp) (fun h => no ((projection ..).mpr ?_))
    obtain ⟨_,_,_,n,_,u⟩ := (statements ..).mp h
    obtain ⟨_,_,ok,_⟩ := (Unified.summary_iff ..).mp u
    exact fun k mem => ((legacy ..).mp (ok k mem)).2

end Dogma.Guarantee.BankByKind.Case
