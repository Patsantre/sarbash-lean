import Dogma.TeamReimburseOnce




set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Pair
open Refund (Case separate)
open Allocation (Sheet)

def outlay (c : Case) (i : Person) :=
  total (fun e => e.what.delivery.giver==i) (receipts c.bank c.cut)
def regained (c : Case) (i : Person) :=
  total (fun e => e.what.delivery.recipient==i) (receipts c.returns c.cut)

def complete (c : Case) (j : Person) (force : Option Form) (b : Sheet) :=
  let xs := receipts c.bank c.cut
  c.form.header.members==[c.payer,j] && c.payer != j &&
  read c.form==some .all && c.settled.through c.cut &&
  Allocation.run c.form c.signatures c.due c.cut [c.payer] c.bank force b==some 0 &&
  xs.any (fun e => e.time==c.settled) &&
  xs.all (fun e => e.time.through c.settled &&
    (e.what.delivery.giver==c.payer || e.what.delivery.giver==j)) &&
  (separate c || separate {c with payer:=j})

def EvidenceOfPayment (c : Case) (j : Person) (force : Option Form) (b : Sheet) :=
  c.form.header.members=[c.payer,j] ∧ c.payer≠j ∧
  read c.form=some .all ∧ c.settled.through c.cut=true ∧
  Allocation.run c.form c.signatures c.due c.cut [c.payer] c.bank force b=some 0 ∧
  (∃ e ∈ receipts c.bank c.cut, e.time=c.settled) ∧
  (∀ e ∈ receipts c.bank c.cut, e.time.through c.settled=true ∧
    (e.what.delivery.giver=c.payer ∨ e.what.delivery.giver=j)) ∧
  (separate c=true ∨ separate {c with payer:=j}=true)

theorem complete_iff (c j force b) :
    complete c j force b=true ↔ EvidenceOfPayment c j force b := by
  simp [complete,EvidenceOfPayment,List.any_eq_true,List.all_eq_true,and_assoc]

theorem splitSum (i j : Person) (xs : List Line) (different : i≠j)
    (both : ∀ e ∈ xs, e.what.delivery.giver=i ∨ e.what.delivery.giver=j) :
    total (fun e => e.what.delivery.giver==i) xs + total (fun e => e.what.delivery.giver==j) xs =
    total (fun _ => true) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have k := ih fun e h => both e (List.mem_cons_of_mem _ h)
    rcases both x (by simp) with h|h <;>
      simp [total,h,different,Ne.symm different] <;> omega

theorem full {c j force b} (h : EvidenceOfPayment c j force b) :
    outlay c c.payer + outlay c j=c.form.header.debt.units ∧
    Edition.Current c.form c.signatures c.due force ∧
    Act.Given c.form.header (c.signatures.map project) c.due := by
  obtain ⟨_,d,r,_,bank,_,who,_⟩ := h
  obtain ⟨_,a,m,_⟩ := (Allocation.result ..).mp bank
  refine ⟨?_,m.1,((united_iff ..).mp a.1).2.2.2.1⟩
  unfold outlay
  rw [splitSum _ _ _ d (fun e k => (who e k).2)]
  simpa using Allocation.fully bank (.inl r)

def calculate (c : Case) (j : Person) (force : Option Form) (b : Sheet) :=
  if complete c j force b then
    Act.divide c.form.header (c.signatures.map project) c.due .yes c.payer j 0
      (outlay c c.payer) (outlay c j) (c.weight c.payer) (c.weight j)
      (regained c c.payer) (regained c j)
  else none

def FairSplit (c : Case) (j : Person) (z : Balance) :=
  0<c.weight c.payer ∧ 0<c.weight j ∧ ∃ k,
    k≤c.form.header.debt.units ∧
    k*(c.weight c.payer+c.weight j)=c.form.header.debt.units*c.weight c.payer ∧
    z.toFirst+regained c c.payer=outlay c c.payer-k ∧
    z.toSecond+regained c j=k-outlay c c.payer

theorem exact (c j force b z) : calculate c j force b=some z ↔
    EvidenceOfPayment c j force b ∧ FairSplit c j z := by
  unfold calculate
  by_cases a : EvidenceOfPayment c j force b
  · obtain ⟨w,_,g⟩ := full a
    have pair := a.1
    rw [if_pos ((complete_iff ..).mpr a),Act.halves,and_iff_right a]
    simp only [FairSplit,quota_iff,Nat.add_zero,w]
    constructor
    · rintro ⟨_,_,_,u,v,_,k,⟨l,_,p⟩,t⟩
      exact ⟨u,v,k,l,p,t⟩
    · rintro ⟨u,v,k,l,p,t⟩
      exact ⟨⟨by decide,g⟩,pair,True.intro,u,v,True.intro,k,⟨l,by omega,p⟩,t⟩
  simp [complete_iff,a]

theorem noSecondCollection {c j force b z} (h : calculate c j force b=some z) :
    (z.toFirst=0 ∧ regained c c.payer=0) ∨
    (z.toSecond=0 ∧ regained c j=0) := by
  obtain ⟨_,_,_,k,_,_,_,_⟩ := (exact ..).mp h
  omega

theorem singleVersion {c j force b z} (h : calculate c j force b=some z)
    {f t ask ts b' n} (h' : Allocation.run f c.signatures c.due t ask ts force b'=some n)
    (k : Edition.key c.form=Edition.key f) : c.form=f := by
  obtain ⟨⟨_,_,_,_,r,_⟩,_⟩ := (exact ..).mp h
  exact Allocation.exclusive r h' k

theorem actual {c j force b z} (h : calculate c j force b=some z) :
    (∀ e ∈ receipts c.bank c.cut, Posted c.form .all c.due e ∧
      (e.what.delivery.giver=c.payer ∨ e.what.delivery.giver=j)) ∧
    (∀ e ∈ receipts c.returns c.cut, c.settled.earlier e.time=true ∧
      (e.what.delivery.recipient=c.payer ∨ e.what.delivery.recipient=j) ∧
      ∀ y ∈ receipts c.bank c.cut, e.uid≠y.uid) := by
  obtain ⟨⟨_,_,r,_,p,_,d,u⟩,_⟩ := (exact ..).mp h
  obtain ⟨k,a,⟨_,f,_⟩,_⟩ := (Allocation.result ..).mp p
  have eq := Option.some.inj (a.2.1.symm.trans r)
  subst k
  constructor
  · intro e m
    obtain ⟨g,y⟩ := List.mem_filter.mp m
    obtain ⟨i,t⟩ := List.mem_filter.mp g
    exact ⟨f.2.2.2.2 _ i t y,(d _ m).2⟩
  · intro e m
    rcases u with u | u
    · obtain ⟨_,g,_,w⟩ := (Refund.movement ..).mp u
      have y := w e m
      exact ⟨y.1,.inl y.2.2.2.2.1,fun a ha => g e (List.mem_filter.mp m).1 a (List.mem_filter.mp ha).1⟩
    · obtain ⟨_,g,_,w⟩ := (Refund.movement ..).mp u
      have y := w e m
      exact ⟨y.1,.inr y.2.2.2.2.1,fun a ha => g e (List.mem_filter.mp m).1 a (List.mem_filter.mp ha).1⟩

end Dogma.Personal.Team.Book.Account.Pair
