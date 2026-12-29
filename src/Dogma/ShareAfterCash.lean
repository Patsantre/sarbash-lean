import Dogma.ShareAfterCashLedger





set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash
open Refund (Case denominator)
open Pair (outlay regained)



structure Entry where
  bank : Nat
  own : Nat
  sent : Nat
  got : Nat
  claim : Nat
  owes : Nat
  deriving DecidableEq, Repr



def Position (c : Case) (i : Person) (r : Entry) :=
  r.bank=outlay c i ∧ r.sent=sent c i ∧ r.got=regained c i ∧
  r.own * denominator c = fund c * c.weight i ∧
  r.bank + (r.sent + r.owes) = r.own + (r.got + r.claim) ∧
  (r.sent + r.owes=0 ∨ r.got + r.claim=0)

def PostedAll (x : File) :=
  Ledger x .all ∧ prior x.c + fund x.c = (debt x.c).units ∧
  Timed x.c ∧ Transfers x.c

def Admissible (x : File) :=
  PostedAll x ∧ 0 < denominator x.c ∧
  ∀ i ∈ x.c.form.header.members, 0 < x.c.weight i ∧ ∃ r, Position x.c i r



def fraction (c : Case) (i : Person) :=
  Series.mixed (fund c * c.weight i) (denominator c)

theorem fraction_iff {c : Case} (h : 0 < denominator c) (i q r) :
    fraction c i=(q,r) ↔ fund c * c.weight i = q * denominator c + r ∧ r < denominator c :=
  Series.mixed_iff h _ _ _

private def raw (c : Case) (i : Person) : Entry :=
  let q := (fraction c i).1
  let b := outlay c i
  let s := sent c i
  let g := regained c i
  ⟨b,q,s,g,b-q-g,q-b-s⟩

private def within (c : Case) (i : Person) :=
  let r := raw c i
  decide ((fraction c i).2=0 ∧ r.sent ≤ r.own-r.bank ∧ r.got ≤ r.bank-r.own)

private theorem compute_iff {c : Case} (h : 0 < denominator c) (i r) :
    within c i=true ∧ raw c i=r ↔ Position c i r := by
  have decomp : fund c * c.weight i =
      (fraction c i).1 * denominator c + (fraction c i).2 :=
    ((fraction_iff h i _ _).mp rfl).1
  simp only [within,decide_eq_true_eq,raw]
  constructor
  · rintro ⟨⟨z,s,g⟩,rfl⟩
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · rw [z, Nat.add_zero] at decomp
      exact decomp.symm
    dsimp only
    omega
  · rcases r with ⟨b,q,s,g,a,d⟩
    simp only [Position,Entry.mk.injEq]
    rintro ⟨rfl,rfl,rfl,m,bal,side⟩
    have eq : fraction c i=(q,0) := (fraction_iff h ..).mpr ⟨by rw [m,Nat.add_zero],h⟩
    rw [eq]
    dsimp only
    omega

def check (x : File) :=
  creditor x == some 0 && timed x.c && transfersOk x.c &&
    decide (0 < denominator x.c) &&
    x.c.form.header.members.all (fun i => decide (0 < x.c.weight i) && within x.c i)

theorem check_iff (x) : check x=true ↔ Admissible x := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,creditor_iff,Nat.zero_add,
    timed_iff,transfers_iff,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨l,b⟩,t⟩,u⟩,h⟩,all⟩
    exact ⟨⟨l,b,t,u⟩,h,fun i m =>
      ⟨(all i m).1,_,(compute_iff h ..).mp ⟨(all i m).2,rfl⟩⟩⟩
  · rintro ⟨⟨l,b,t,u⟩,h,all⟩
    refine ⟨⟨⟨⟨⟨l,b⟩,t⟩,u⟩,h⟩,?_⟩
    intro i m
    obtain ⟨pos,r,p⟩ := all i m
    exact ⟨pos,((compute_iff h ..).mpr p).1⟩



def account (x : File) (i : Person) : Option Entry :=
  if check x && decide (i ∈ x.c.form.header.members) then some (raw x.c i) else none

theorem account_iff (x i r) : account x i=some r ↔
    Admissible x ∧ i ∈ x.c.form.header.members ∧ Position x.c i r := by
  unfold account
  split
  · rename_i ok
    simp only [Bool.and_eq_true,check_iff,decide_eq_true_eq] at ok
    obtain ⟨a,m⟩ := ok
    obtain ⟨_,p⟩ := (a.2.2 i m).2
    have w := ((compute_iff a.2.1 ..).mpr p).1
    simp only [Option.some.injEq,a,m,true_and,← compute_iff a.2.1,w]
  · rename_i no
    simp only [Bool.and_eq_true,check_iff,decide_eq_true_eq] at no
    exact ⟨fun e => (by cases e),fun ⟨a,m,_⟩ => (no ⟨a,m⟩).elim⟩

theorem every_member {x : File} (h : Admissible x) (i) :
    (∃ r, account x i=some r) ↔ i ∈ x.c.form.header.members := by
  constructor
  · rintro ⟨r,e⟩
    exact ((account_iff ..).mp e).2.1
  · intro m
    obtain ⟨r,p⟩ := (h.2.2 i m).2
    exact ⟨r,(account_iff ..).mpr ⟨h,m,p⟩⟩

theorem exact_units {x i r} (a : account x i=some r) :
    creditor x=some 0 ∧ fraction x.c i=(r.own,0) ∧
    r.claim+r.got=r.bank-r.own ∧ r.owes+r.sent=r.own-r.bank ∧
    (r.claim=0 ∨ r.owes=0) := by
  obtain ⟨h,_,_,_,_,m,b,s⟩ := (account_iff ..).mp a
  refine ⟨(creditor_iff ..).mpr ⟨h.1.1,by rw [Nat.zero_add]; exact h.1.2.1⟩,
    (fraction_iff h.2.1 ..).mpr ⟨by rw [m,Nat.add_zero],h.2.1⟩,?_⟩
  omega

theorem no_rounding {x : File} {i q r} (m : i ∈ x.c.form.header.members)
    (f : fraction x.c i=(q,r)) (nonzero : r≠0) (j) : account x j=none := by
  cases ans : account x j with
  | none => rfl
  | some z =>
    obtain ⟨a,ha⟩ := (every_member ((account_iff ..).mp ans).1 i).mpr m
    exact (nonzero (Prod.mk.inj (f.symm.trans (exact_units ha).2.1)).2).elim



def room (x : File) (i j : Person) : Option Nat := do
  let a ← account x i
  let b ← account x j
  return min a.owes b.claim

theorem room_iff (x i j n) : room x i j=some n ↔
    Admissible x ∧ i ∈ x.c.form.header.members ∧ j ∈ x.c.form.header.members ∧
    ∃ a b, Position x.c i a ∧ Position x.c j b ∧
      n ≤ a.owes ∧ n ≤ b.claim ∧ (n=a.owes ∨ n=b.claim) := by
  simp only [room,bind,pure,Option.bind_eq_some,Option.some.injEq,account_iff]
  constructor
  · rintro ⟨a,⟨h,m,p⟩,b,⟨_,l,q⟩,e⟩
    exact ⟨h,m,l,a,b,p,q,by omega⟩
  · rintro ⟨h,m,l,a,b,p,q,k,t,w⟩
    exact ⟨a,⟨h,m,p⟩,b,⟨h,l,q⟩,by omega⟩

theorem no_self {x i n} (a : room x i i=some n) : n=0 := by
  cases h : account x i with
  | none => simp [room,h] at a
  | some z =>
    have side := (exact_units h).2.2.2.2
    simp [room,h] at a
    omega

end Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash
