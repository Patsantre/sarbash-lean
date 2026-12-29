import Dogma.HarmBeforeGround
import Dogma.LossRegister






set_option autoImplicit false
namespace Dogma.Guarantee.Harm.Before

structure Expense where
  loss : Key
  outlay : Dogma.Injury.Value.Register.Outlay
  currency : Key
  who : Person
  restores : Evidence
  ordinary : Nat
  link : Link
  shift : Option (Item Main.Refund) := none
  priorBank : Nat := 0
  priorPrincipal : Nat := 0

def real (e : Expense) : Dogma.Injury.Value.Line :=
  ⟨e.loss,e.outlay.known,e.restores==.yes,.spent,e.outlay.money⟩

def extra (e : Expense) := e.outlay.money-e.ordinary

def specific (p : Packet) (e : Expense) : Dogma.Injury.Value.Line :=
  {real e with caused:=(real e).caused && linked p e.link, estimate:=extra e}

def ceiling (p : Packet) (e : Expense) := Dogma.Injury.Value.charge (specific p e)

def Qualifies (p : Packet) (e : Expense) := e.restores=.yes ∧ Causal p e.link

theorem real_iff (e n) : Dogma.Injury.Value.charge (real e)=n ↔
    (e.restores=.yes ∧ n=e.outlay.money) ∨ (e.restores≠.yes ∧ n=0) := by
  change (if (e.restores==Evidence.yes) && true then e.outlay.money else 0)=n ↔ _
  cases e.restores <;> simp <;> exact eq_comm

theorem amount_iff (p e n) : ceiling p e=n ↔
    (Qualifies p e ∧ n=e.outlay.money-e.ordinary) ∨ (¬Qualifies p e ∧ n=0) := by
  change (if (e.restores==Evidence.yes && linked p e.link) && true
    then extra e else 0)=n ↔ _
  split <;> rename_i h <;> simp only [Bool.and_true,Bool.and_eq_true,beq_iff_eq,linked_iff] at h
  · change Qualifies p e at h
    simp [h,extra,eq_comm]
  · change ¬Qualifies p e at h
    simp [h,eq_comm]

theorem positive_iff (p e) : 0<ceiling p e ↔
    e.ordinary<e.outlay.money ∧ e.restores=.yes ∧
      ((p.baseless=.yes ∧ e.link.demandCause=.yes) ∨
       (paper p e.link.kind=.yes ∧ e.link.paperCause=.yes)) := by
  change 0<ceiling p e ↔ e.ordinary<e.outlay.money ∧ Qualifies p e
  rcases (amount_iff p e _).mp rfl with ⟨q,h⟩|⟨q,h⟩ <;> simp [q,h] <;> omega

theorem real_bound (p e) : ceiling p e ≤ Dogma.Injury.Value.charge (real e) := by
  rcases (amount_iff p e _).mp rfl with ⟨⟨r,_⟩,h⟩|⟨_,h⟩
  · have b := (real_iff e _).mpr (Or.inl ⟨r,rfl⟩)
    omega
  · omega

def recorded (p : Packet) (e : Expense) :=
  let a := roles p
  let l := e.link
  filed p && (text p).object==.money e.currency &&
    (e.who==a.issuer || e.who==a.principal) && e.outlay.event != a.request &&
    l.doc==a.doc && l.claim==a.request && l.byWhom==a.named &&
    l.event==e.outlay.event && l.payer==e.who &&
    received p e.outlay.spent && e.outlay.spent.through e.outlay.known &&
    e.outlay.known.through p.cut && (e.restores==.yes || e.restores==.no) &&
    resolved p l

def Record (p : Packet) (e : Expense) :=
  filed p=true ∧ (text p).object=.money e.currency ∧
  (e.who=(roles p).issuer ∨ e.who=(roles p).principal) ∧ e.outlay.event≠p.f.main.demand ∧
  e.link.doc=(text p).id ∧ e.link.claim=p.f.main.demand ∧
  e.link.byWhom=(text p).parties.named ∧ e.link.event=e.outlay.event ∧
  e.link.payer=e.who ∧
  (∃ u, Review.arrived p.f=some u ∧ (Review.point u).earlier e.outlay.spent=true) ∧
  e.outlay.spent.through e.outlay.known=true ∧ e.outlay.known.through p.cut=true ∧
  (e.restores=.yes ∨ e.restores=.no) ∧ resolved p e.link=true

theorem recorded_iff (p e) : recorded p e=true ↔ Record p e := by
  simp [recorded,Record,received_iff,roles,and_assoc]



def establish (p : Packet) (e : Expense) : Option Nat :=
  if recorded p e then some (ceiling p e) else none

theorem establish_iff (p e n) : establish p e=some n ↔ Record p e ∧
    ((Qualifies p e ∧ n=e.outlay.money-e.ordinary) ∨ (¬Qualifies p e ∧ n=0)) := by
  rw [← amount_iff,← recorded_iff]
  cases h : recorded p e <;> simp [establish,h]

theorem independent (p e s a b) :
    establish p {e with shift:=s,priorBank:=a,priorPrincipal:=b}=establish p e := rfl

def moved (e : Expense) := (e.shift.map (fun r => r.what.amount)).getD 0

def other (p : Packet) (e : Expense) :=
  if e.who=(roles p).issuer then (roles p).principal else (roles p).issuer

def transfer (p : Packet) (e : Expense) (r : Item Main.Refund) :=
  r.deal==(text p).id && r.uid != p.f.main.demand && r.uid != e.outlay.event &&
  r.what.payment==e.outlay.event && r.what.fromParty==other p e && r.what.toParty==e.who &&
  r.what.asset==(text p).object && r.what.received &&
  e.outlay.spent.earlier r.time && r.time.through p.cut &&
  decide (0<r.what.amount ∧ r.what.amount≤extra e)

theorem transfer_iff (p e r) : transfer p e r=true ↔
    r.deal=(text p).id ∧ r.uid≠p.f.main.demand ∧ r.uid≠e.outlay.event ∧
    r.what.payment=e.outlay.event ∧ r.what.fromParty=other p e ∧ r.what.toParty=e.who ∧
    r.what.asset=(text p).object ∧ r.what.received=true ∧
    e.outlay.spent.earlier r.time=true ∧ r.time.through p.cut=true ∧
    0<r.what.amount ∧ r.what.amount≤extra e := by
  simp [transfer,and_assoc]

def shifted (p : Packet) (e : Expense) := e.shift.all (transfer p e)

theorem shifted_iff (p e) : shifted p e=true ↔ ∀ r, e.shift=some r → transfer p e r=true := by
  cases h : e.shift <;> simp [shifted,h,Option.all]

theorem moved_bound (p e) (h : shifted p e=true) : moved e≤extra e := by
  cases s : e.shift with
  | none => simp [moved,s]
  | some r =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,b⟩ := (transfer_iff ..).mp ((shifted_iff ..).mp h r s)
    simpa [moved,s] using b



def shares (p : Packet) (e : Expense) : Split :=
  let n := ceiling p e
  let m := min n (moved e)
  if e.who=(roles p).issuer then ⟨n-m,m,0⟩ else ⟨m,n-m,0⟩

theorem division (p e) : (shares p e).bank+(shares p e).applicant=ceiling p e := by
  unfold shares
  split <;> simp <;> omega

def Allocation (p : Packet) (e : Expense) (a b : Nat) :=
  (Qualifies p e ∧ a+b=e.outlay.money-e.ordinary ∧
    ((e.who=(roles p).issuer ∧ b=moved e) ∨
     (e.who=(roles p).principal ∧ a=moved e))) ∨
  (¬Qualifies p e ∧ a=0 ∧ b=0)

theorem shares_iff (p e a b) (r : Record p e) (s : shifted p e=true) :
    (shares p e).bank=a ∧ (shares p e).applicant=b ↔ Allocation p e a b := by
  have who := r.2.2.1
  have sep : (roles p).principal≠(roles p).issuer := by
    have t := ((filed_iff p).mp r.1).2.1
    simp [three] at t
    exact t.1.2
  have m := moved_bound p e s
  unfold extra at m
  unfold Allocation shares
  rcases (amount_iff p e _).mp rfl with ⟨q,h⟩|⟨q,h⟩
  · rcases who with w|w
    · have ne := Ne.symm sep
      simp [q,w,ne,h]
      omega
    · simp [q,w,sep,h]
      omega
  · simp [q,h,eq_comm]

def accounted (p : Packet) (e : Expense) :=
  recorded p e && shifted p e &&
  decide (e.priorBank≤(shares p e).bank ∧ e.priorPrincipal≤(shares p e).applicant)

def rest (p : Packet) (e : Expense) : Split :=
  ⟨(shares p e).bank-e.priorBank,(shares p e).applicant-e.priorPrincipal,0⟩

def award (p : Packet) (e : Expense) :=
  if accounted p e then some (rest p e) else none

def Entitled (p : Packet) (e : Expense) (z : Split) :=
  Record p e ∧ (∀ r, e.shift=some r → transfer p e r=true) ∧ z.borrowing=0 ∧
  Allocation p e (z.bank+e.priorBank) (z.applicant+e.priorPrincipal)

theorem award_iff (p e z) : award p e=some z ↔ Entitled p e z := by
  simp only [award,accounted,Bool.and_eq_true,decide_eq_true_eq,Entitled,← shifted_iff,← recorded_iff]
  by_cases r : recorded p e=true
  · by_cases s : shifted p e=true
    · rw [← shares_iff p e _ _ ((recorded_iff ..).mp r) s]
      cases z
      simp [r,s,rest]
      omega
    · simp [s]
  · simp [r]

theorem once (p e z) (h : award p e=some z) :
    establish p e=some (z.bank+z.applicant+e.priorBank+e.priorPrincipal) ∧
    z.bank+z.applicant+e.priorBank+e.priorPrincipal≤Dogma.Injury.Value.charge (real e) := by
  obtain ⟨r,s,_,a⟩ := (award_iff ..).mp h
  obtain ⟨b,c⟩ := (shares_iff p e _ _ r ((shifted_iff ..).mpr s)).mpr a
  have w := division p e
  have l := real_bound p e
  simp only [establish,(recorded_iff ..).mpr r,if_true,Option.some.injEq]
  omega


def fits (p : Packet) (e : Expense) (a b : Nat) :=
  (award p e).any fun z => decide (a≤z.bank ∧ b≤z.applicant)

theorem fits_iff (p e a b) : fits p e a b=true ↔
    ∃ z, Entitled p e z ∧ a≤z.bank ∧ b≤z.applicant := by
  cases h : award p e <;> simp [fits,← award_iff,h,Option.any]

theorem sharp (p e z) (h : award p e=some z) (n : Nat) :
    (∀ a b, fits p e a b=true → a+b+e.priorBank+e.priorPrincipal≤n) ↔ ceiling p e≤n := by
  have w := (once p e z h).1
  rw [establish,if_pos ((recorded_iff ..).mpr ((award_iff ..).mp h).1)] at w
  rw [Option.some.inj w]
  simp only [fits,h,Option.any,decide_eq_true_eq]
  constructor
  · exact fun t => t _ _ ⟨Nat.le_refl _,Nat.le_refl _⟩
  · intro t a b u
    omega



def portion (e : Expense) (yes : Bool) :=
  if e.restores==.yes && yes then extra e else 0

def fromPaper (p : Packet) (e : Expense) :=
  if recorded p e then some (portion e (causes p e.link).unreliable) else none

theorem document_iff (p e n) (pos : 0<n) : fromPaper p e=some n ↔
    Record p e ∧ e.restores=.yes ∧ paper p e.link.kind=.yes ∧
    e.link.paperCause=.yes ∧ e.outlay.money=e.ordinary+n := by
  simp only [fromPaper,portion,causes,grounds,← recorded_iff]
  split
  · next h =>
    split <;> rename_i t <;>
      simp only [Bool.and_eq_true,beq_iff_eq] at t <;>
      simp only [h,true_and,Option.some.injEq,extra]
    · simp [t.1,t.2.1,t.2.2]; omega
    · exact ⟨fun v => (Nat.ne_of_gt pos v.symm).elim,fun v => (t ⟨v.1,v.2.1,v.2.2.1⟩).elim⟩
  · next h => simp [h]

theorem union (p e) :
    ceiling p e=max (portion e (causes p e.link).unreasonable)
      (portion e (causes p e.link).unreliable) := by
  change (if (e.restores==Evidence.yes && linked p e.link) && true then extra e else 0)=_
  unfold linked portion
  cases (e.restores==Evidence.yes) <;> cases (causes p e.link).unreasonable <;>
    cases (causes p e.link).unreliable <;> simp



def credit (p : Packet) (e : Expense) (a b : Nat) :=
  if fits p e a b then
    some {e with priorBank:=e.priorBank+a,priorPrincipal:=e.priorPrincipal+b}
  else none

theorem credit_iff (p e a b f) : credit p e a b=some f ↔
    (∃ z, Entitled p e z ∧ a≤z.bank ∧ b≤z.applicant) ∧
    f={e with priorBank:=e.priorBank+a,priorPrincipal:=e.priorPrincipal+b} := by
  rw [← fits_iff]
  cases h : fits p e a b <;> simp [credit,h,eq_comm]

theorem remainder (p e z a b f) (h : award p e=some z) (k : credit p e a b=some f) :
    award p f=some ⟨z.bank-a,z.applicant-b,0⟩ := by
  obtain ⟨⟨w,t,l,r⟩,rfl⟩ := (credit_iff ..).mp k
  have same := Option.some.inj (((award_iff ..).mpr t).symm.trans h)
  subst w
  obtain ⟨c,s,_,u⟩ := (award_iff ..).mp h
  apply (award_iff ..).mpr
  refine ⟨c,s,rfl,?_⟩
  change Allocation p e (z.bank-a+(e.priorBank+a)) (z.applicant-b+(e.priorPrincipal+b))
  rw [show z.bank-a+(e.priorBank+a)=z.bank+e.priorBank by omega,
      show z.applicant-b+(e.priorPrincipal+b)=z.applicant+e.priorPrincipal by omega]
  exact u

theorem exhausted (p e z) (h : award p e=some z) :
    ∃ f, credit p e z.bank z.applicant=some f ∧ award p f=some ⟨0,0,0⟩ ∧
      ∀ a b, fits p f a b=true ↔ a=0 ∧ b=0 := by
  have t := (credit_iff p e z.bank z.applicant _).mpr
    ⟨⟨z,(award_iff ..).mp h,Nat.le_refl _,Nat.le_refl _⟩,rfl⟩
  have v := remainder _ _ _ _ _ _ h t
  simp only [Nat.sub_self] at v
  exact ⟨_,t,v,fun a b => by simp [fits,v,Option.any]⟩

end Dogma.Guarantee.Harm.Before
