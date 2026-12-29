import Dogma.HarmPresentationBook




set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Guarantee.Harm.Before.Presentation.Receipt

structure Label where
  call : Key
  loss : Key
  refund : Main.Refund
abbrev Posting := Item Label

def counts (p : Packet) (e : Expense) (person : Person) (x : Posting) :=
  let m := x.what.refund
  let a := roles p
  x.deal==a.doc && x.what.call==a.request && x.what.loss==e.loss &&
    m.payment==e.outlay.event && m.fromParty==a.named && m.toParty==person &&
    m.asset==(text p).object && m.received && decide (0<m.amount) &&
    e.outlay.spent.earlier x.time && x.time.through p.cut

theorem counts_iff (p e person x) : counts p e person x=true ↔
    x.deal=(text p).id ∧ x.what.call=p.f.main.demand ∧ x.what.loss=e.loss ∧
    x.what.refund.payment=e.outlay.event ∧ x.what.refund.fromParty=(text p).parties.named ∧
    x.what.refund.toParty=person ∧ x.what.refund.asset=(text p).object ∧
    x.what.refund.received=true ∧ 0<x.what.refund.amount ∧
    e.outlay.spent.earlier x.time=true ∧ x.time.through p.cut=true := by
  simp [counts,roles,and_assoc]

def total (p : Packet) (e : Expense) (person : Person) : List Posting → Nat
  | [] => 0
  | x::xs => (if counts p e person x then x.what.refund.amount else 0) + total p e person xs

def credited (p : Packet) (e : Expense) (xs : List Posting) :=
  {e with priorBank:=total p e (roles p).issuer xs, priorPrincipal:=total p e (roles p).principal xs}

def after (p : Packet) (e : Expense) (x : Posting) :=
  !(counts p e (roles p).issuer x || counts p e (roles p).principal x) ||
    e.shift.all (fun y => y.time.earlier x.time)
def keys (p : Packet) (e : Expense) (xs : List Posting) :=
  p.f.main.demand :: e.outlay.event :: (EventKeys.opt e.shift ++ xs.map Item.uid)

def ready (p : Packet) (m : Option Pause.Letter) (e : Expense) (xs : List Posting) (full : Evidence) :=
  full==.yes && m.all (refused p) && e.priorBank==0 && e.priorPrincipal==0 &&
  Trace.ordered xs && EventKeys.distinct (keys p e xs) && xs.all (after p e)
def Ready (p : Packet) (m : Option Pause.Letter) (e : Expense) (xs : List Posting) (full : Evidence) :=
  full=.yes ∧ (∀ k,m=some k → refused p k=true) ∧ e.priorBank=0 ∧ e.priorPrincipal=0 ∧
  Trace.Admissible xs ∧ EventKeys.Unique (keys p e xs) ∧
  ∀ x∈xs, (counts p e (roles p).issuer x=true ∨ counts p e (roles p).principal x=true) →
    ∀ y, e.shift=some y → y.time.earlier x.time=true

theorem ready_iff (p m e xs full) : ready p m e xs full=true ↔ Ready p m e xs full := by
  have imp (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  have opt {α : Type} (f : α → Bool) (u : Option α) :
      u.all f=true ↔ ∀ y,u=some y → f y=true := by cases u <;> simp [Option.all]
  simp only [ready,Ready,after,Bool.and_eq_true,beq_iff_eq,opt,Trace.ordered_iff,
    EventKeys.distinct_iff,List.all_eq_true,imp,Bool.or_eq_true,and_assoc]

def claim (p : Packet) (m : Option Pause.Letter) (e : Expense) (xs : List Posting) (full : Evidence) :=
  if ready p m e xs full then award p (credited p e xs) else none
theorem claim_iff (p m e xs full z) :
    claim p m e xs full=some z ↔ Ready p m e xs full ∧ Entitled p (credited p e xs) z := by
  rw [←ready_iff,←award_iff]
  unfold claim
  split <;> simp_all

theorem balance (p m e xs full z) (h : claim p m e xs full=some z) :
    z.bank+z.applicant+total p e (roles p).issuer xs+total p e (roles p).principal xs =
      ceiling p e ∧ ceiling p e≤e.outlay.money := by
  have k := ((claim_iff ..).mp h).2
  have a := (once _ _ _ ((award_iff ..).mpr k)).1
  rw [establish,if_pos ((recorded_iff ..).mpr k.1)] at a
  refine ⟨(Option.some.inj a).symm,?_⟩
  rcases (amount_iff p e _).mp rfl with h'|h' <;> omega

theorem noDouble (p e x)
    (a : filed p=true) (h : counts p e (roles p).issuer x=true) :
    counts p e (roles p).principal x=false := by
  have t := ((filed_iff ..).mp a).2.1
  simp [three] at t
  have k := ((counts_iff ..).mp h).2.2.2.2.2.1
  apply Bool.eq_false_iff.mpr
  intro g
  exact t.1.2 ((((counts_iff ..).mp g).2.2.2.2.2.1).symm.trans k)
end Dogma.Guarantee.Harm.Before.Presentation.Receipt
