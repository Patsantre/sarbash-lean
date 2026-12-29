import Dogma.ExchangeExceptions






set_option autoImplicit false
namespace Dogma.Exchange.Restriction.Supply

inductive Function where | water | heating | shop deriving Repr, DecidableEq

structure Site where
  asset : Key
  owner : Person
  use : Function
  consumers : List Person
  deriving Repr, DecidableEq

structure Meter where
  agreement : Deal
  price : Key
  performance : Key
  supply : Key
  site : Key
  deriving Repr, DecidableEq

structure Order where
  pair : Pair
  due : Moment
  entries : List (Item Delivery)
  complete : Bool
  meter : Meter
  site : Site
  today : Moment
  deriving Repr, DecidableEq

structure Rule where
  sector : Function
  opens : Moment
  closes : Moment
  restrictions : Act
  deriving Repr, DecidableEq

def ordinary (x : Order) : Case := ⟨x.pair,x.due,x.entries,{}⟩
def unpaid (x : Order) :=
  available (ordinary x) x.pair.first.creditor .suspend x.today false

def delayed (x : Order) :=
  Linked x.pair ∧ Trace.Admissible x.entries ∧ 0 < x.pair.first.units ∧
    0 < x.pair.second.units ∧ Received x.pair.second x.today x.entries 0 ∧
    Received x.pair.first x.today x.entries 0 ∧ x.due.earlier x.today = true

theorem delayed_iff (x) : unpaid x = true ↔ delayed x := by
  rw [unpaid,available_iff]
  simp only [Available,delayed,ordinary,cap,ceiling,Option.getD,Nat.le_refl,or_false,
    true_and,Bool.false_eq_true]
  constructor
  · rintro ⟨a,_,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,a.2.2.2.2.1,b,c,d,e,f⟩

def applicable (x : Order) :=
  let p := x.pair
  x.complete && x.meter.agreement == p.first.deal && x.meter.price == p.first.key &&
  x.meter.performance == p.second.key && p.second.object == Object.service x.meter.supply &&
  (match p.first.object with | .money _ => true | _ => false) &&
  p.first.conduct == Mode.doAct && p.second.conduct == Mode.doAct &&
  x.meter.site == x.site.asset && x.site.owner == p.first.debtor &&
  x.site.use != Function.shop && unpaid x

def Episode (x : Order) :=
  x.complete = true ∧ x.meter.agreement = x.pair.first.deal ∧ x.meter.price = x.pair.first.key ∧
  x.meter.performance = x.pair.second.key ∧ x.pair.second.object = .service x.meter.supply ∧
  (∃ u, x.pair.first.object = .money u) ∧ x.pair.first.conduct = .doAct ∧
  x.pair.second.conduct = .doAct ∧ x.meter.site = x.site.asset ∧
  x.site.owner = x.pair.first.debtor ∧ x.site.use ≠ .shop ∧ delayed x

theorem episode_iff (x) : applicable x = true ↔ Episode x := by
  cases e : x.pair.first.object <;> simp [applicable,Episode,e,and_assoc,delayed_iff]

def outsiders (x : Order) :=
  x.site.consumers.filter (fun p => p != x.site.owner && p != x.pair.first.creditor)

theorem public (x p) : p ∈ outsiders x ↔
    p ∈ x.site.consumers ∧ p ≠ x.site.owner ∧ p ≠ x.pair.first.creditor := by
  simp [outsiders,List.mem_filter]

def selected (x : Order) (r : Rule) :=
  if x.site.use == r.sector && r.opens.through x.today && x.today.earlier r.closes
  then r.restrictions else Act.mk false false

def maximum (n : Nat) (ban : Bool) : Limits :=
  ⟨if ban then some 0 else none, some n⟩

def constrained (x : Order) (r : Rule) :=
  let n := x.pair.second.units
  let a := selected x r
  {ordinary x with law:=⟨maximum n a.noHold,maximum n a.noExit⟩}

def answerFor (x : Order) (r : Rule) :=
  let a := constrained x r
  let k := x.pair.first.creditor
  (available a k .suspend x.today false,available a k .abandon x.today false)

theorem result (x r) (h : Episode x) :
    answerFor x r = (!(selected x r).noHold,!(selected x r).noExit) := by
  have ok : unpaid x = true := (delayed_iff ..).mpr h.2.2.2.2.2.2.2.2.2.2.2
  cases j : selected x r with
  | mk a b =>
    cases a <;> cases b <;>
      simp [answerFor,constrained,ordinary,j,available,maximum,cap,ceiling,mayEnd,unpaid] at * <;>
      simp_all <;> omega

def options (x : Order) (laws : List Rule) :=
  if applicable x then laws.map (answerFor x) else []

def Permitted (x : Order) (laws : List Rule) (p q : Bool) :=
  Episode x ∧ ∃ r ∈ laws, p = (!(selected x r).noHold) ∧ q = (!(selected x r).noExit)

theorem both_iff (x laws p q) :
    (p,q) ∈ options x laws ↔ Permitted x laws p q := by
  unfold options Permitted
  split
  next ok =>
    have h := (episode_iff ..).mp ok
    simp only [List.mem_map,result _ _ h,Prod.mk.injEq,h,true_and]
    exact exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm
  next no => simp [← episode_iff,no]

theorem noAct (x) (h : Episode x) (r : Rule)
    (e : x.site.use ≠ r.sector ∨ x.today.earlier r.opens = true ∨ r.closes.through x.today = true) :
    options x [r] = [(true,true)] := by
  have a : ¬(x.site.use = r.sector ∧ r.opens.through x.today = true ∧ x.today.earlier r.closes = true) := by
    simp only [Moment.before_iff,Moment.through_iff] at e ⊢
    rintro ⟨k,l,m⟩
    rcases e with u|u|u
    · contradiction
    · omega
    · omega
  simp [options,(episode_iff ..).mpr h,result _ _ h,selected,and_assoc,a]

end Dogma.Exchange.Restriction.Supply
