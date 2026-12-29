import Dogma.Intercreditor




set_option autoImplicit false
namespace Dogma.Rank

structure State where
  juniorOpen : Nat
  toForward : Nat
  seniorOpen : Nat
  titleMoved : Nat
  deriving Repr, DecidableEq

def reconcile (low high paid due sent : Nat) : Option State :=
  if paid ≤ low ∧ due ≤ paid ∧ sent ≤ due ∧ sent ≤ high then
    some ⟨low-paid,due-sent,high-sent,sent⟩
  else none

def Balanced (low high paid due sent : Nat) (s : State) :=
  due ≤ paid ∧ s.juniorOpen + paid = low ∧ s.toForward + sent = due ∧
    s.seniorOpen + s.titleMoved = high ∧ s.titleMoved = sent

theorem allocation_iff (low high paid due sent : Nat) (s : State) :
    reconcile low high paid due sent = some s ↔ Balanced low high paid due sent s := by
  cases s
  simp only [reconcile,Balanced]
  split <;> simp <;> omega

theorem conserved {low high paid due sent : Nat} {s : State}
    (h : reconcile low high paid due sent = some s) :
    s.juniorOpen + s.seniorOpen + s.titleMoved + paid = low + high ∧
      s.toForward + s.titleMoved = due := by
  rw [allocation_iff] at h
  unfold Balanced at h
  omega

def duty (c : Pact) (x : Item Delivery) : Bond :=
  ⟨c.serial,c.serial,x.uid,.agreement,c.junior.creditor,c.senior.creditor,
    .doAct,c.junior.object,c.terms.owed x.what.units⟩

def resulting (c : Pact) (s : State) : Bond :=
  { c.senior with creditor:=c.junior.creditor,units:=s.titleMoved,
                  basis:=.assignment,source:=c.serial }

def proceedings (c : Pact) (x : Item Delivery) :=
  quoted c && !c.debtorAssent && c.junior.direct x &&
    decide (x.what.units ≤ c.junior.units)

def Cause (c : Pact) (x : Item Delivery) :=
  BankPair c ∧ c.debtorAssent = false ∧ Qualifies c.junior x ∧ x.what.units ≤ c.junior.units

theorem cause_iff (c : Pact) (x : Item Delivery) :
    proceedings c x = true ↔ Cause c x := by
  simp [proceedings,Cause,quoted_iff,direct_iff,and_assoc]

def transferRequired (c : Pact) (x : Item Delivery) :=
  proceedings c x && decide (0<c.senior.units ∧ 0 < (duty c x).units)

theorem restore_iff (c : Pact) (x : Item Delivery) :
    transferRequired c x = true ↔ Cause c x ∧ 0<c.senior.units ∧ 0 < c.terms.owed x.what.units := by
  simp [transferRequired,cause_iff,duty]



def distribute (c : Pact) (x : Item Delivery) (ys : List (Item Delivery)) (t : Moment) :=
  if proceedings c x && Trace.ordered (x::ys) && x.time.through t then
    reconcile c.junior.units c.senior.units x.what.units (duty c x).units
      (volume (duty c x) t ys)
  else none

def Law (c : Pact) (x : Item Delivery) (ys : List (Item Delivery)) (t : Moment) (s : State) :=
  Cause c x ∧ Trace.Admissible (x::ys) ∧ x.time.through t = true ∧
  ∃ n, Received (duty c x) t ys n ∧
    Balanced c.junior.units c.senior.units x.what.units (c.terms.owed x.what.units) n s

theorem distribute_iff (c : Pact) (x : Item Delivery) (ys : List (Item Delivery))
    (t : Moment) (s : State) :
    distribute c x ys t = some s ↔ Law c x ys t s := by
  simp only [distribute,Law,← received_iff]
  have one : ∀ (n : Nat) (P : Nat → Prop), (∃ k, n = k ∧ P k) ↔ P n :=
    fun n P => ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩
  rw [one]
  split
  · next h =>
      simp only [Bool.and_eq_true,cause_iff,Trace.ordered_iff] at h
      simp [h.1.1,h.1.2,h.2,allocation_iff,duty]
  · next h =>
      simp only [Bool.and_eq_true,cause_iff,Trace.ordered_iff] at h
      exact ⟨(fun he => by cases he),fun ⟨a,b,c,_⟩ => False.elim (h ⟨⟨a,b⟩,c⟩)⟩

theorem which_claim {c : Pact} {x : Item Delivery} {ys : List (Item Delivery)}
    {t : Moment} {s : State} (h : distribute c x ys t = some s) :
    (resulting c s).debtor = c.senior.debtor ∧
    (resulting c s).creditor = c.junior.creditor ∧
    (resulting c s).key = c.senior.key ∧
    (resulting c s).units = volume (duty c x) t ys ∧
    s.juniorOpen + s.seniorOpen + (resulting c s).units + x.what.units =
      c.junior.units + c.senior.units := by
  obtain ⟨_,_,_,n,p,a⟩ := (distribute_iff _ _ _ _ _).mp h
  rw [← received_iff] at p
  unfold Balanced at a
  simp [resulting]
  omega

def received : Item Delivery := ⟨1,2,⟨5,1⟩,⟨8,10,30,.money 1,40⟩⟩
def send (id pos amount : Nat) : Item Delivery :=
  ⟨id,22,⟨5,pos⟩,⟨22,30,20,.money 1,amount⟩⟩
def fstTransfer := send 2 2 12
def nextTransfer := send 3 3 18

theorem gradual :
    transferRequired pact received = true ∧
    distribute pact received [fstTransfer,nextTransfer] ⟨5,1⟩ = some ⟨10,30,60,0⟩ ∧
    distribute pact received [fstTransfer,nextTransfer] ⟨5,2⟩ = some ⟨10,18,48,12⟩ ∧
    distribute pact received [fstTransfer,nextTransfer] ⟨5,3⟩ = some ⟨10,0,30,30⟩ ∧
    distribute {pact with knows:=false} received [fstTransfer] ⟨5,2⟩ = some ⟨10,18,48,12⟩ ∧
    distribute {pact with debtorAssent:=true} received [] ⟨5,1⟩ = none := by decide

theorem counterexamples :
    distribute pact received [send 2 0 12] ⟨5,3⟩ = none ∧
    distribute pact received [send 2 1 12] ⟨5,3⟩ = none ∧
    distribute pact received [send 2 2 31] ⟨5,3⟩ = none ∧
    distribute pact received [fstTransfer,send 2 3 12] ⟨5,3⟩ = none ∧
    distribute pact received [{fstTransfer with deal:=10}] ⟨5,3⟩ = some ⟨10,30,60,0⟩ ∧
    distribute pact received [{fstTransfer with what:={fstTransfer.what with recipient:=21}}]
      ⟨5,3⟩ = some ⟨10,30,60,0⟩ := by decide


def gap (high first second : Nat) := first+second-high

theorem possible_jointly (high first second : Nat) :
    gap high first second = 0 ↔ ∃ rest, first + second + rest = high := by
  unfold gap
  constructor
  · intro h; exact ⟨high-(first+second),by omega⟩
  · rintro ⟨_,_⟩; omega

theorem conflict :
    gap 24 15 10 = 1 ∧ gap 25 15 10 = 0 ∧ 15 ≤ 24 ∧ 10 ≤ 24 := by decide

def simultaneous (high promised1 promised2 sent1 sent2 : Nat) : Option (Nat × Nat) :=
  if promised1+promised2 ≤ high ∧ sent1 ≤ promised1 ∧ sent2 ≤ promised2 then
    some (high-(sent1+sent2),promised1+promised2-(sent1+sent2))
  else none

theorem simultaneous_iff (high a b x y r due : Nat) :
    simultaneous high a b x y = some (r,due) ↔
    a+b ≤ high ∧ x ≤ a ∧ y ≤ b ∧ r+x+y = high ∧ due = (a-x)+(b-y) := by
  unfold simultaneous
  split <;> simp <;> omega

theorem actualJoint :
    simultaneous 30 15 10 8 3 = some (19,14) ∧
    simultaneous 30 10 15 3 8 = some (19,14) ∧
    simultaneous 24 15 10 8 3 = none ∧
    simultaneous 30 15 10 16 0 = none := by decide

end Dogma.Rank
