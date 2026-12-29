import Dogma.Warning
import Dogma.EventKeys
set_option autoImplicit false
namespace Dogma.Secondary.Warning




structure Evidence where
  oldDefence : Bool
  goodPrice : Nat
  reduced : Bool
  exercised : Bool
  deriving Repr, DecidableEq

def price (face : Nat) (f : Evidence) :=
  if f.oldDefence && f.reduced then min face f.goodPrice else face

def spent (p : Process) (e : Item Delivery) (f : Evidence) :=
  min (price p.obligation.debt.units f) (min e.what.units (min p.amount p.obligation.bound))

def canObject (r : Path) (miss : Bool) (f : Evidence) :=
  r == .recourse && miss && f.oldDefence

structure Answer where
  route : Path
  fromParty : Person
  debtor : Person
  basis : Key
  gross : Nat
  mayObject : Bool
  challenged : Nat
  net : Nat
  deriving DecidableEq, Repr

def compute (p : Process) (e : Item Delivery) (r : Path) (miss : Bool) (f : Evidence) :=
  let n := spent p e f
  let b := canObject r miss f
  let q := if b && f.exercised then n-f.goodPrice else 0
  Answer.mk r p.obligation.additional p.obligation.debt.debtor e.uid n b q (n-q)

def Valid (p : Process) (e : Item Delivery) (r : Path) (miss : Bool) (f : Evidence) (z : Answer) :=
  z.route = r ∧ z.fromParty = p.obligation.additional ∧ z.debtor = p.obligation.debt.debtor ∧
    z.basis = e.uid ∧ z.gross = spent p e f ∧
    (z.mayObject = true ↔ r = .recourse ∧ miss = true ∧ f.oldDefence = true) ∧
    z.challenged = (if z.mayObject = true ∧ f.exercised = true then z.gross-f.goodPrice else 0) ∧
    z.net+z.challenged = z.gross

theorem compute_iff (p : Process) (e : Item Delivery) (r : Path) (miss : Bool)
    (f : Evidence) (z : Answer) : compute p e r miss f = z ↔ Valid p e r miss f z := by
  constructor
  · rintro rfl; simp [Valid,compute,canObject,and_assoc];split <;> omega
  · cases z with
    | mk path payer debtor basis gross poss q net =>
      simp only [Valid]
      rintro ⟨rfl,rfl,rfl,rfl,rfl,h,hq,hnet⟩
      have hp : poss = canObject path miss f := by
        have eqBool (a b : Bool) (w : a = true ↔ b = true) : a = b := by
          cases a <;> cases b <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
        apply eqBool
        simpa [canObject,and_assoc] using h
      subst poss
      simp only [compute,Bool.and_eq_true,Answer.mk.injEq,true_and]
      exact ⟨hq.symm,by omega⟩

def ids (p : Process) (e : Item Delivery) (letters records : List DeliveryRecord) :=
  p.callId :: e.uid :: ((p.suit.map Prod.fst).toList ++ letters.map Item.uid ++ records.map Item.uid)



def titled (p : Process) :=
  (regime .citation p.obligation.additional p.obligation.basis).isSome

theorem titled_iff (p : Process) : titled p=true ↔
    named .citation p.obligation.additional p.obligation.basis ∨
    p.obligation.basis=.security false := by
  simp only [titled,←regime_iff]
  cases p.obligation.basis with
  | company l n b => by_cases w : p.obligation.additional ∈ l ∧ b<n <;> simp [regime,w]
  | security x => cases x <;> simp [regime]
  | _ => simp [regime]




def recover (p : Process) (v : Test) (policy : Policy) (cut : Moment)
    (e : Item Delivery) (letters records : List DeliveryRecord) (f : Evidence) : Option (Option Answer) :=
  if !EventKeys.distinct (ids p e letters records) then none else
  if titled p && supported p cut e && decide (0 < spent p e f) then do
    let r ← route p.obligation.basis policy
    some (r.map fun k => compute p e k (omission v p e.time letters records) f)
  else some none

theorem recover_iff (p : Process) (v : Test) (policy : Policy) (cut : Moment)
    (e : Item Delivery) (letters records : List DeliveryRecord) (f : Evidence) (z : Answer) :
    recover p v policy cut e letters records f = some (some z) ↔
    EventKeys.Unique (ids p e letters records) ∧
    titled p=true ∧ supported p cut e = true ∧ 0 < spent p e f ∧ ∃ r, route p.obligation.basis policy = some (some r) ∧
      Valid p e r (omission v p e.time letters records) f z := by
  unfold recover
  rw [←EventKeys.distinct_iff]
  cases EventKeys.distinct (ids p e letters records)
  case false => simp
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,true_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split
  case inr g => simp [←and_assoc,g]
  next g =>
    simp only [g.1.1,g.1.2,g.2,true_and]
    cases route p.obligation.basis policy with
    | none => simp [bind,Option.bind]
    | some m => cases m <;> simp [bind,Option.bind,compute_iff,and_assoc]

theorem no_double (p : Process) (e : Item Delivery) (r : Path) (miss : Bool)
    (f : Evidence) (z : Answer) (h : Valid p e r miss f z) :
    z.net ≤ e.what.units ∧ z.net ≤ p.obligation.bound ∧ z.net ≤ p.amount ∧
      (f.reduced = true → z.challenged = 0) ∧ (z.challenged > 0 →
          f.oldDefence = true ∧ miss = true ∧ z.route = .recourse ∧ f.exercised = true) := by
  obtain ⟨hr,_,_,_,g,m,q,s⟩ := h
  unfold spent price at g
  constructor; · omega
  constructor; · omega
  constructor; · omega
  constructor
  · intro k;split at q
    · next x =>
      have y := (m.mp x.1).2.2
      simp [y,k] at g;omega
    · assumption
  · intro x; split at q
    · next e => exact ⟨(m.mp e.1).2.2,(m.mp e.1).2.1,hr.trans (m.mp e.1).1,e.2⟩
    · omega

theorem opposed (p : Process) (e : Item Delivery) (f : Evidence) (z : Answer)
    (h : Valid p e .recourse true f z) (d : f.oldDefence = true) (k : f.exercised = true) :
    z.net = min z.gross f.goodPrice := by
  obtain ⟨_,_,_,_,_,m,q,s⟩ := h
  rw [if_pos ⟨m.mpr ⟨rfl,rfl,d⟩,k⟩] at q;omega

end Dogma.Secondary.Warning
