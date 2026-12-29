import Dogma.PromiseReceipts
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Personal.Promise.Natural



def History (f : File) (t : Moment) (xs : List (Item Delivery)) :=
  f.debt.conduct=.doAct ∧ f.debt.debtor≠f.debt.creditor ∧ 0<f.debt.units ∧
  f.born.through t=true ∧ Trace.Admissible xs ∧
  ∀ x ∈ xs, Qualifies f.debt x ∧ f.born.through x.time=true ∧ x.time.through t=true

def proper (f : File) (t : Moment) (xs : List (Item Delivery)) :=
  f.debt.conduct==.doAct && f.debt.debtor != f.debt.creditor && decide (0<f.debt.units) &&
  f.born.through t && Trace.ordered xs &&
  xs.all fun x => f.debt.direct x && f.born.through x.time && x.time.through t

theorem history_iff (f t xs) : proper f t xs=true ↔ History f t xs := by
  simp [proper,History,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]



structure Terms where
  agreed : Evidence
  possible : Evidence
  deriving DecidableEq, Repr

def same (c : Cover) (f : File) (t : Moment) (n : Nat) : Frame :=
  ⟨c.guaranty,{f.debt with units:=n},
    now (included c.guaranty c.words c.catalogue c.agreements c.signed f) c.signed t f &&
    decide (c.guaranty.effectiveFrom≤t.day) && c.guaranty.activeOn t.day,none,0,c.spent⟩

def Authorized (c : Cover) (f : File) (t : Moment) :=
  Founded c.guaranty ∧
  included c.guaranty c.words c.catalogue c.agreements c.signed f=true ∧
  c.signed.through t=true ∧
  (∃ u, f.defaultAt=some u ∧ f.born.through u=true ∧ u.through t=true) ∧
  c.guaranty.effectiveFrom≤t.day ∧ c.guaranty.activeOn t.day=true ∧
  f.debt.debtor=c.guaranty.debtor ∧ f.debt.creditor=c.guaranty.creditor ∧
  (c.guaranty.scope=.specified f.debt.key ∨ c.guaranty.scope=.allExistingAndFuture)

theorem boundAt (c f t n) : eligible (same c f t n)=true ↔ Authorized c f t := by
  simp only [threshold,same,Authorized,Bool.and_eq_true,decide_eq_true_eq,available,and_assoc]

def deliver (c : Cover) (f : File) (t : Moment) (n : Nat) (a : Terms) :=
  if a.agreed=.yes ∧ a.possible=.yes then demand .inKind (same c f t n)
  else none

theorem deliver_iff (c f t n a r) :
    deliver c f t n a=some r ↔
    a.agreed=.yes ∧ a.possible=.yes ∧ Authorized c f t ∧
    c.guaranty.totalPaymentLimit=none ∧ 0<n ∧
    r=⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,f.debt.key,f.debt.object,n⟩ := by
  unfold deliver
  by_cases h : a.agreed=.yes ∧ a.possible=.yes
  · rw [if_pos h,experiment,boundAt]
    simp only [h.1,h.2,true_and,same,suit]
  rw [if_neg h]
  exact iff_of_false (by simp) (fun j => h ⟨j.1,j.2.1⟩)



inductive Amount where
  | unknown
  | known (s : Option Suit)
  deriving DecidableEq, Repr



def unpriced (c : Cover) (f : File) (t : Moment) (currency : Key) :=
  if (recover c ⟨f,f.debt,currency,1,.damages⟩ t).isSome then Amount.unknown
  else .known none

def ordinary (c : Cover) (f : File) (t : Moment) (n : Nat) (currency : Key) (loss : Option Nat) :=
  match f.debt.object with
  | .money k => Amount.known (recover c ⟨f,f.debt,k,n,.principal⟩ t)
  | _ => match loss with
    | none => unpriced c f t currency
    | some q => .known (recover c ⟨f,f.debt,currency,q,.damages⟩ t)

structure Answer where
  account : Account
  usual : Amount
  special : Option Suit
  terms : Terms
  deriving DecidableEq, Repr

def read (c : Cover) (f : File) (t : Moment) (xs : List (Item Delivery))
    (a : Terms) (k : Key) (loss : Option Nat) :=
  if proper f t xs then
    let b := balance f.debt t xs
    some (Answer.mk b (ordinary c f t b.openAmount k loss) (deliver c f t b.openAmount a) a)
  else none

theorem read_iff (c f t xs a k loss z) :
    read c f t xs a k loss=some z ↔ History f t xs ∧
      (∃ n, Received f.debt t xs n ∧ Balances f.debt.units n z.account) ∧
      z.usual=ordinary c f t z.account.openAmount k loss ∧
      z.special=deliver c f t z.account.openAmount a ∧ z.terms=a := by
  rw [←balance_iff,←history_iff,read]
  cases proper f t xs
  · simp
  simp only [if_true,Option.some.injEq,true_and]
  constructor
  · rintro rfl;exact ⟨rfl,rfl,rfl,rfl⟩
  cases z; simp only; rintro ⟨u,rfl,rfl,rfl⟩; rw [u]

end Dogma.Personal.Promise.Natural
