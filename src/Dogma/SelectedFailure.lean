import Dogma.BankRecognition


set_option autoImplicit false
namespace Dogma.Venue.Bank.Path

def bearer (c : Case) (b : Service) :=
  if fitting c b && b.chosenBy==c.claim.creditor && b.chosenBy != c.claim.debtor then
    some c.claim.creditor else none

theorem selection (c b p) : bearer c b=some p ↔
    Match c b ∧ b.chosenBy=c.claim.creditor ∧ b.chosenBy≠c.claim.debtor ∧
      p=c.claim.creditor := by
  unfold bearer
  split
  · next h =>
    simp only [Bool.and_eq_true,matches_iff,beq_iff_eq,bne_iff_ne] at h
    simp only [Option.some.injEq,h.1.1,h.1.2,h.2,true_and]
    exact ⟨fun e => ⟨h.1.2 ▸ h.2,e.symm⟩,fun e => e.2.symm⟩
  · next h =>
    simp only [Bool.and_eq_true,matches_iff,beq_iff_eq,bne_iff_ne] at h
    constructor
    · intro k;cases k
    · rintro ⟨a,b,c,_⟩
      exact h ⟨⟨a,b⟩,c⟩

theorem chosen (f t z) (h : inspect f t=some z) :
    bearer f.c f.order.what.destination=some f.c.claim.creditor ∧
    f.order.what.destination.chosenBy≠f.c.claim.debtor := by
  obtain ⟨_,_,_,_,_,_,_,m,a,b,_⟩ := (valid ..).mp ((ledger ..).mp h).1
  exact ⟨(selection ..).mpr ⟨m,a,b,rfl⟩,b⟩


structure Failure where
  institution : Key
  affected : Item Row
  deriving Repr, DecidableEq


structure Recovery where
  source : Item Row
  asOf : Moment
  total : Nat
  deriving Repr, DecidableEq

def linkedLoss (f : File) (t : Moment) (d : Item Failure) (r : Recovery) :=
  d.deal==f.order.deal && d.uid != f.order.uid &&
    (atDate f t).all (fun x => x.uid != d.uid) &&
    d.what.institution==f.order.what.destination.institution &&
    d.what.affected.time.earlier d.time && d.time.through t &&
    r.source==d.what.affected && r.asOf==t && decide (r.total<f.order.what.amount)

def Related (f : File) (t : Moment) (d : Item Failure) (r : Recovery) :=
  d.deal=f.order.deal ∧ d.uid≠f.order.uid ∧ (∀ x∈atDate f t,x.uid≠d.uid) ∧
    d.what.institution=f.order.what.destination.institution ∧
    d.what.affected.time.earlier d.time=true ∧ d.time.through t=true ∧
    r.source=d.what.affected ∧ r.asOf=t ∧ r.total<f.order.what.amount

theorem related (f t d r) : linkedLoss f t d r=true ↔ Related f t d r := by
  simp [linkedLoss,Related,List.all_eq_true,and_assoc]

def suspended (f : File) (t : Moment) (d : Item Failure) (r : Recovery) :=
  if inspect f t=some (.institution d.what.affected) ∧ linkedLoss f t d r=true then
    some (f.c.claim.creditor,f.order.what.amount-r.total)
  else none

def exposure (f : File) (t : Moment) (d : Option (Item Failure)) (r : Option Recovery) :=
  d.bind fun m => r.bind (suspended f t m)

theorem amount (f t d r p n) :
    suspended f t d r = some (p,n) ↔
      inspect f t=some (.institution d.what.affected) ∧ Related f t d r ∧
      bearer f.c f.order.what.destination=some p ∧ n>0 ∧ n+r.total=f.order.what.amount := by
  unfold suspended
  split
  · next h =>
    rw [related] at h
    have k := (chosen _ _ _ h.1).1
    obtain ⟨_,_,_,_,_,_,_,_,lt⟩ := h.2
    simp only [Option.some.injEq,Prod.mk.injEq,h.1,h.2,true_and,k]
    exact ⟨fun ⟨e,_b⟩ => ⟨e,by omega,by omega⟩,
      fun ⟨e,_,_b⟩ => ⟨e,by omega⟩⟩
  · next h =>
    rw [related] at h
    constructor
    · intro k;cases k
    · rintro ⟨a,b,_⟩
      exact h ⟨a,b⟩

theorem witness (f t d r p n) : exposure f t d r=some (p,n) ↔
    ∃ m k, d=some m ∧ r=some k ∧ inspect f t=some (.institution m.what.affected) ∧
      Related f t m k ∧ bearer f.c f.order.what.destination=some p ∧
      n>0 ∧ n+k.total=f.order.what.amount := by
  cases d <;> cases r <;> simp [exposure,amount]

theorem residual (f t d r p n) (h : exposure f t d r=some (p,n)) :
    p=f.c.claim.creditor ∧ p≠f.c.claim.debtor ∧ n≤f.c.claim.units ∧
      ∃ x, inspect f t=some (.institution x) ∧
        byChoice f.c f.order.what.destination x.what.entry=some p ∧
        credit .clientEntry (.institution x)=0 := by
  obtain ⟨m,k,_,_,ok,_,a,_,e⟩ := (witness ..).mp h
  obtain ⟨_,b,c,g⟩ := (selection ..).mp a
  rw [g]
  have lim := (once _ _ _ ok).2.2
  exact ⟨rfl,b ▸ c,by omega,_,ok,((recognized _ _ _ ok _).mp rfl).2,rfl⟩
end Dogma.Venue.Bank.Path
