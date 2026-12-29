import Dogma.PaidAsNewFile



set_option autoImplicit false
set_option maxRecDepth 6000

namespace Dogma.Assumption.Takeover.PaidAsNew
open Internal (amount face)
abbrev Liability := Obligations.DebtAssumption.Mode


def balance (x : Internal.Record) : Option (Liability × Nat) := do
  if !check x then none else
    let (s,d) ← ((book x).atTime cut seen).toOption
    if d.mode = route x.text.clause then some (d.mode,s.account.remaining) else none

theorem balance_iff (x a r) :
    balance x = some (a,r) ↔
    Payment x ∧ Posted x ∧ a = route x.text.clause ∧ r + amount x = face x := by
  have gate : balance x = some (a,r) ↔
      Payment x ∧ ∃ s d, (book x).atTime cut seen = .ok (s,d) ∧
        d.mode = route x.text.clause ∧ d.mode = a ∧ s.account.remaining = r := by
    cases z : (book x).atTime cut seen with
    | error e => simp [balance,z,Except.toOption]
    | ok p =>
      obtain ⟨s,d⟩ := p
      by_cases h : d.mode = route x.text.clause <;>
        cases g : check x <;> simp [balance,z,g,h,← check_iff,Except.toOption]
      exact ⟨fun ⟨q,w⟩ => ⟨s,d,⟨rfl,rfl⟩,h,h.trans q,w⟩,
        fun ⟨_,_,⟨rfl,rfl⟩,_,q,w⟩ => ⟨h.symm.trans q,w⟩⟩
  rw [gate]
  constructor
  · rintro ⟨h,s,d,ok,m,rfl,rfl⟩
    have p : Posted x := ⟨s,d,ok,m⟩
    obtain ⟨u,e,t,_,_,_,_,_,q⟩ := external x h p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (ok.symm.trans t))
    exact ⟨h,p,m,q⟩
  · rintro ⟨h,p,rfl,rhs⟩
    obtain ⟨s,d,ok,m,_,_,_,_,q⟩ := external x h p
    exact ⟨h,s,d,ok,m,m,Nat.add_right_cancel (q.trans rhs.symm)⟩

def review (x : Internal.Record) (t : Internal.Timing) (f : Internal.Facts)
    (v : Internal.Reading) : Option (Liability × Nat × Internal.Decision) := do
  let (a,r) ← balance x
  let d ← allocate x t f v
  return (a,r,d)

theorem review_iff (x t f v a r d) :
    review x t f v = some (a,r,d) ↔
    balance x = some (a,r) ∧ allocate x t f v = some d := by
  cases e : balance x with
  | none => simp [review,e]
  | some b =>
    obtain ⟨k,u⟩ := b
    cases g : allocate x t f v <;> simp [review,e,g,and_assoc]



def Right (x : Internal.Record) (t : Internal.Timing) (f : Internal.Facts)
    (v : Internal.Reading) (a : Liability) (r y : Nat) :=
  Payment x ∧ Posted x ∧ a = route x.text.clause ∧ r + amount x = face x ∧
    Internal.Supports x t f ∧ Clear x t f ∧ Share x f v y

theorem right_iff (x t f v a r y) :
    review x t f v = some (a,r,.claim y) ↔ Right x t f v a r y := by
  rw [review_iff,balance_iff,claim_iff]
  exact ⟨fun ⟨⟨h,p,m,b⟩,_,s,c,q⟩ => ⟨h,p,m,b,s,c,q⟩,
    fun ⟨h,p,m,b,s,c,q⟩ => ⟨⟨h,p,m,b⟩,h,s,c,q⟩⟩




theorem charged_iff (x t f v a r y) :
    review x t f v = some (a,r,.claim y) ↔
    Payment x ∧ Internal.Supports x t f ∧ Clear x t f ∧
      (v = .part ∨ amount x = face x) ∧ a = route x.text.clause ∧ 0 < y ∧
      ∃ s d k, (book x).atTime cut seen = .ok (s,d) ∧ d.mode = a ∧
        s.account.remaining = r ∧ f.own = some k ∧ s.incomingPayments = [⟨cut,k+y,a⟩] := by
  rw [right_iff]
  constructor
  · rintro ⟨h,p,m,b,u,c,w,k,e,pos,total⟩
    obtain ⟨s,d,g,vote,entry,_,_,_,r0⟩ := external x h p
    exact ⟨h,u,c,w,m,pos,s,d,k,g,vote.trans m.symm,
      Nat.add_right_cancel (r0.trans b.symm),e,by rw [entry,total,vote,m]⟩
  · rintro ⟨h,u,c,w,m,pos,s,d,k,g,mode,rfl,e,entry⟩
    have p : Posted x := ⟨s,d,g,mode.trans m⟩
    obtain ⟨i,j,z,_,line,_,_,_,b⟩ := external x h p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (g.symm.trans z))
    rw [line,mode] at entry
    exact ⟨h,p,m,b,u,c,w,k,e,pos,by simpa using entry.symm⟩

def rawTitle (x : Internal.Record) : Option Defence.Counter :=
  ((book x).inside cut seen (fun _ => id)).toOption.bind (·.title)

def token (y : Nat) : Defence.Counter := ⟨7,2,3,1,y,true,.ordinary⟩

theorem unadjusted (x) (h : Payment x) (p : Posted x) :
    rawTitle x = some (token (amount x)) := by
  simp [rawTitle,gross x h p,Except.toOption,Compare.D.taken,Nat.ne_of_gt h.positive,token]


def title (x : Internal.Record) (t : Internal.Timing) (f : Internal.Facts)
    (v : Internal.Reading) : Option (Liability × Nat × Defence.Counter) := do
  let some (a,r,.claim y) := review x t f v | none
  let c ← rawTitle x
  return (a,r,{c with quantity := y})

theorem title_iff (x t f v a r c) :
    title x t f v = some (a,r,c) ↔
    ∃ y, Right x t f v a r y ∧ c = token y := by
  simp only [← right_iff]
  cases z : review x t f v with
  | none => simp [title,z]
  | some b =>
    obtain ⟨i,j,d⟩ := b
    cases d with
    | claim y =>
      have ok := (right_iff ..).mp z
      rw [show title x t f v = some (i,j,token y) by
        simp [title,z,unadjusted x ok.1 ok.2.1,token]]
      simp [eq_comm,and_assoc]
    | _ => simp [title,z]



theorem compare (x t f v a r y) (h : review x t f v = some (a,r,.claim y)) :
    Internal.result x t f v =
      (if x.text.clause = .ordinary then some (.claim y) else none) ∧
    title x t f v = some (a,r,token y) ∧
    (rawTitle x = some (token y) ↔ f.own = some 0) ∧
    ∃ k, f.own = some k ∧ 0 < y ∧ k + y = amount x ∧
       y ≤ amount x ∧ r + k + y = face x := by
  have right := (right_iff ..).mp h
  obtain ⟨p,j,_,bal,_,_,_,k,w,pos,sum⟩ := right
  refine ⟨by rw [previous,((review_iff ..).mp h).2],
    (title_iff ..).mpr ⟨y,(right_iff ..).mp h,rfl⟩,?_,k,w,pos,sum,by omega,by omega⟩
  rw [unadjusted x p j,w]
  constructor
  · intro eq
    have z : amount x = y := congrArg (·.quantity) (Option.some.inj eq)
    exact congrArg some (show k = 0 by omega)
  · intro eq
    have u : k = 0 := Option.some.inj eq
    rw [show amount x = y by omega]

end Dogma.Assumption.Takeover.PaidAsNew
