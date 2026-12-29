import Dogma.Conditions
import Dogma.EventKeys




set_option autoImplicit false
namespace Dogma.Conditions.Music

inductive Reading where | author | bindingApproval
  deriving Repr, DecidableEq

structure Approval where
  patron : Person
  musician : Person
  appearance : Key
  deriving Repr, DecidableEq

structure Engagement where
  concert : Item Key
  bonus : Bond
  fee : Bond
  approvals : List (Item Approval)
  payments : List (Item Delivery)
  voluntary : List Key
  deriving Repr, DecidableEq

def proper (a : Engagement) :=
  let b := a.bonus
  let c := a.fee
  monetary b && monetary c && b.key != c.key && b.source == c.source && b.deal == a.concert.deal && c.deal == a.concert.deal &&
  b.debtor == c.debtor && b.creditor == c.creditor && b.debtor != b.creditor &&
  b.basis == .agreement && c.basis == .agreement && b.object == c.object &&
  b.conduct == .doAct && c.conduct == .doAct &&
  Trace.ordered a.approvals && Trace.ordered a.payments &&
  EventKeys.disjoint a.approvals a.payments &&
  EventKeys.disjoint [a.concert] a.approvals && EventKeys.disjoint [a.concert] a.payments

def observed (a : Engagement) (t : Moment) :=
  {a with approvals:=through a.approvals t,payments:=through a.payments t}

def considered (a : Engagement) (t : Moment) :=
  a.concert.time.through t && proper (observed a t)

def liked (a : Engagement) (cut : Moment) :=
  a.approvals.any (fun e => e.deal == a.concert.deal &&
    e.what == ⟨a.bonus.debtor,a.bonus.creditor,a.concert.what⟩ &&
    a.concert.time.earlier e.time && e.time.earlier cut)

theorem liked_iff (a : Engagement) (t : Moment) :
    liked a t = true ↔ ∃ e ∈ a.approvals, e.deal = a.concert.deal ∧
      e.what = ⟨a.bonus.debtor,a.bonus.creditor,a.concert.what⟩ ∧
      a.concert.time.earlier e.time = true ∧ e.time.earlier t = true := by
  simp [liked,List.any_eq_true,and_assoc]



def assessable (a : Engagement) (t : Moment) :=
  a.payments.all (fun m => !(m.time.through t && a.bonus.direct m) || liked a m.time)

theorem assessable_iff (a : Engagement) (t : Moment) :
    assessable a t = true ↔
      ∀ m ∈ a.payments, m.time.through t = true → Qualifies a.bonus m → liked a m.time = true := by
  simp only [assessable,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,← direct_iff]
  apply forall_congr'
  intro m
  apply forall_congr'
  intro _
  cases m.time.through t <;> cases a.bonus.direct m <;> simp

def inScope (v : Reading) (a : Engagement) (t : Moment) :=
  considered a t && (v == .author || assessable a t)

def collectible (v : Reading) (a : Engagement) (t : Moment) :=
  if inScope v a t then
    some (if v == .bindingApproval && liked a t then (balance a.bonus t a.payments).openAmount else 0)
  else none

def supported (a : Engagement) (e : Item Delivery) (t : Moment) :=
  let q := observed a t
  q.concert.time.through t && proper q && assessable q e.time &&
    decide (e ∈ q.payments) && q.bonus.direct e &&
    decide (e.uid ∈ q.voluntary) && liked q e.time &&
    decide (volume q.bonus e.time q.payments ≤ q.bonus.units)

theorem supported_iff (a : Engagement) (e : Item Delivery) (t : Moment) :
    let q := observed a t
    supported a e t = true ↔ q.concert.time.through t=true ∧ proper q = true ∧
      assessable q e.time = true ∧ e ∈ q.payments ∧ Qualifies q.bonus e ∧
      e.uid ∈ q.voluntary ∧ liked q e.time = true ∧
      ∃ n, Received q.bonus e.time q.payments n ∧ n ≤ q.bonus.units := by
  simp [supported,direct_iff,← received_iff,and_assoc]

theorem before_cut (a e t) (ok : supported a e t=true) :
    e ∈ a.payments ∧ e.time.through t=true := by
  exact List.mem_filter.mp ((supported_iff ..).mp ok).2.2.2.1

theorem sameEvents (a b e t) (eq : observed a t=observed b t) :
    supported a e t=supported b e t := by simp only [supported,eq]

theorem never_forced (a : Engagement) (t : Moment) :
    collectible .author a t=some 0 ↔ considered a t=true := by cases h : considered a t <;> simp [collectible,inScope,h]
theorem noEntry (v a t) : collectible v a t=none ↔ inScope v a t=false := by
  cases h : inScope v a t <;> simp [collectible,h]

theorem alternative_iff (v : Reading) (a : Engagement) (t : Moment) (n : Nat) (p : 0 < n) :
    collectible v a t = some n ↔ inScope v a t=true ∧ v = .bindingApproval ∧ liked a t = true ∧
      ∃ m, Received a.bonus t a.payments m ∧ m + n = a.bonus.units := by
  cases check : inScope v a t
  · simp [collectible,check]
  simp only [collectible,check,if_true,true_and,Option.some.injEq,Bool.and_eq_true,
    beq_iff_eq,← received_iff,balance,settle]
  split
  · next h => simp [h]; omega
  · next h =>
      constructor
      · intro bad; omega
      · rintro ⟨y,z,_⟩; exact False.elim (h ⟨y,z⟩)

theorem apart (a : Engagement) (e : Item Delivery) (h : proper a = true)
    (g : a.bonus.direct e = true) : a.fee.direct e = false := by
  have keys : a.bonus.key ≠ a.fee.key := by
    simp [proper,and_assoc] at h
    exact h.2.2.1
  have k := ((direct_iff _ _).mp g).2.1
  simp [Bond.direct,k,keys]

def award : Bond := ⟨7,17,1,.agreement,10,20,.doAct,.money 1,10⟩
def fee := {award with key:=8,units:=40}
def consent (pos : Nat) : Item Approval := ⟨2,17,⟨5,pos⟩,⟨10,20,80⟩⟩
def paid (k n : Nat) : Item Delivery := ⟨k,17,⟨5,k⟩,⟨k,10,20,.money 1,n⟩⟩
def file (agreed : Nat) (es : List (Item Delivery)) : Engagement :=
  ⟨⟨1,17,⟨5,1⟩,80⟩,award,fee,[consent agreed],es,[7]⟩
def day : Moment := ⟨5,10⟩
def unpaid := file 2 [paid 8 40]
def full := file 2 [paid 7 10,paid 8 40]

theorem musician :
    proper unpaid = true ∧ liked unpaid day = true ∧ collectible .author unpaid day = some 0 ∧
    collectible .bindingApproval unpaid day = some 10 ∧
    (balance fee day unpaid.payments).openAmount = 0 ∧
    supported full (paid 7 10) day = true ∧ collectible .bindingApproval full day = some 0 ∧
    supported {full with voluntary:=[]} (paid 7 10) day = false ∧
    supported full (paid 8 40) day = false ∧
    supported (file 2 [paid 7 11]) (paid 7 11) day = false ∧
    supported (file 8 [paid 7 10]) (paid 7 10) day = false ∧
    collectible .bindingApproval (file 2 [paid 7 6]) day = some 4 ∧
    collectible .bindingApproval (file 2 [paid 7 4,paid 7 4]) day=none ∧
    collectible .author (file 2 [paid 7 4,paid 7 4]) day=none ∧
    collectible .bindingApproval (file 2 [paid 7 4,{paid 7 4 with uid:=9,time:=⟨5,9⟩}])
      day=some 2 ∧
    collectible .bindingApproval (file 2 [{paid 7 4 with uid:=2}]) day=none := by decide

theorem earlierPayment (a : Engagement) (t : Moment) (m : Item Delivery)
    (p : m ∈ a.payments) (d : m.time.through t = true) (q : Qualifies a.bonus m)
    (before : liked a m.time = false) :
    collectible .bindingApproval a t = none := by
  have bad : assessable a t = false := by
    cases h : assessable a t
    · rfl
    have x := (assessable_iff ..).mp h m p d q
    simp [before] at x
  exact (noEntry ..).mpr (by simp [inScope,bad])

def initial := {paid 7 10 with time := ⟨4,9⟩}
def early := file 2 [initial]
theorem order :
    collectible .author early day = some 0 ∧
    collectible .bindingApproval early day = none ∧
    collectible .bindingApproval (file 8 [paid 7 10]) day = none ∧
    supported early initial day = false ∧
    collectible .bindingApproval (file 2 [{paid 8 40 with time:=⟨4,9⟩}]) day = some 10 ∧
    proper {full with fee:={fee with source:=28},bonus:={award with source:=83}} = false ∧
    collectible .author {full with fee:={fee with source:=28}} day = none ∧
    collectible .bindingApproval {full with fee:={fee with source:=28}} day = none := by decide

end Dogma.Conditions.Music
