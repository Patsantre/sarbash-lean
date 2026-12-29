import Dogma.StaffCause
set_option autoImplicit false
namespace Dogma.Redress.Actors.Tasks.Cause

abbrev Money := List (Item Delivery)

def person (v a i t xs) :=
  if decide v a i t xs==.yes then some i.debt.debtor else none

theorem party (v a i t xs p) :
    person v a i t xs=some p ↔ Attributed v a i t xs ∧ i.debt.debtor=p := by
  rw [person,Defects.if_result,beq_iff_eq,because,Option.some.injEq]

def damages (v : Scope) (a : Register) (f : Fault.File) (t : Moment) (xs : List Row)
    (l : Loss) :=
  if decide v a f.breach (Fault.record f.close t) xs==.yes then
    Fault.award .business .text f t l else none

theorem consequence (v a f t xs l b) :
    damages v a f t xs l=some b ↔
    Attributed v a f.breach (Fault.record f.close t) xs ∧
    Fault.liable (Fault.resolve .business .text f t)=.yes ∧ Interest f.breach t l ∧
    l.id≠f.breach.debt.key ∧ newDuty f.breach l=b := by
  rw [damages,Defects.if_result,beq_iff_eq,because,Fault.attach]

theorem alone (v a f t xs ys l b c)
    (h : damages v a f t xs l=some b) (k : damages v a f t ys l=some c) :
    b=c ∧ b.units=l.units ∧ b.debtor=f.breach.debt.debtor ∧
    b.creditor=f.breach.debt.creditor ∧ b.key=l.id ∧
    person v a f.breach (Fault.record f.close t) xs=some b.debtor := by
  obtain ⟨w,_,_,_,rfl⟩ := (consequence ..).mp h
  obtain ⟨_,_,_,_,rfl⟩ := (consequence ..).mp k
  exact ⟨rfl,rfl,rfl,rfl,rfl,(party ..).mpr ⟨w,rfl⟩⟩

def proper (xs : List Row) (l : Loss) (b : Bond) (ys : Money) :=
  Trace.ordered ys && EventKeys.disjoint (xs.map Row.event) ys &&
  ys.all (fun e => !(b.direct e) || l.atTime.earlier e.time)

def Legitimate (xs : List Row) (l : Loss) (b : Bond) (ys : Money) :=
  Trace.Admissible ys ∧ (∀ x∈xs,∀ y∈ys,x.event.uid≠y.uid) ∧
  ∀ e∈ys,Qualifies b e → l.atTime.earlier e.time=true

theorem allowed (xs l b ys) : proper xs l b ys=true ↔ Legitimate xs l b ys := by
  simp only [proper,Legitimate,Bool.and_eq_true,Trace.ordered_iff,EventKeys.disjoint_iff,
    List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,List.mem_map,and_assoc]
  apply and_congr_right;intro _
  apply and_congr
  · simp
  apply forall_congr';intro e;apply forall_congr';intro _
  rw [←direct_iff]
  cases b.direct e <;> simp

def account (v a f t xs l ys) :=
  match damages v a f t xs l with
  | none => none
  | some b => if proper xs l b ys then some (balance b t ys) else none

theorem recovered (v a f t xs l ys z) : account v a f t xs l ys=some z ↔
    ∃ b,damages v a f t xs l=some b ∧ Legitimate xs l b ys ∧
      ∃ n,Received b t ys n ∧ Balances b.units n z := by
  cases h : damages v a f t xs l with
  | none => simp [account,h]
  | some b =>
    simp only [account,h,Defects.if_result,allowed,Option.some.injEq,balance_iff]
    exact ⟨fun k => ⟨b,rfl,k⟩,fun ⟨_,e,q⟩ => e.symm ▸ q⟩

theorem oneLoss (v a f t xs l ys z) (h : account v a f t xs l ys=some z) :
    z.credited+z.openAmount=l.units ∧
    z.credited+z.extra=volume (newDuty f.breach l) t ys ∧
    (z.openAmount=0 ∨ z.extra=0) ∧
    ∃ x∈xs, Made v a f.breach (Fault.record f.close t) x := by
  obtain ⟨b,g,_,n,d,w⟩ := (recovered ..).mp h
  obtain ⟨j,_,_,_,rfl⟩ := (consequence ..).mp g
  rw [(received_iff ..).mpr d]
  exact ⟨w.1,w.2.1,w.2.2,j.2.2⟩
end Dogma.Redress.Actors.Tasks.Cause
