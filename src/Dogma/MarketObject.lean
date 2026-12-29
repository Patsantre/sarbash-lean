import Dogma.ReplaceValue




set_option autoImplicit false
namespace Dogma.Injury.Replace.MarketObject


structure Pair where
  original : Target
  creditor : Person
  debtor : Person
  stopped : Moment
  currency : Key
  candidate : Object
  deriving DecidableEq, Repr

def pair (c : Contract) (x : Object) : Pair :=
  ⟨target c, c.duty.creditor, c.duty.debtor, c.stopped, c.currency, x⟩

inductive Occasion where
  | agreement (id : Deal) (buyer seller : Person) (agreed : Moment)
  | market (place : Nat) (priced : Moment)
  deriving DecidableEq, Repr

def signing (d : NewDeal) := Occasion.agreement d.contract d.victim d.seller d.agreed
def listing (q : Spot) := Occasion.market q.place q.atTime

def Occasion.time : Occasion → Moment
  | .agreement _ _ _ t | .market _ t => t

structure Finding where
  objects : Pair
  occasion : Occasion
  known : Moment
  result : Evidence
  deriving Repr



structure Transit where
  objects : Pair
  fromPlace : Nat
  destination : Nat
  absent : Evidence
  reasonable : Evidence
  known : Moment
  freight : Option Nat
  other : Option Nat
  deriving Repr

def Transit.terms (t : Transit) (x y : Nat) : Elsewhere :=
  ⟨t.fromPlace,t.absent,t.reasonable,t.known,x,y,t.destination,t.objects.original,
    t.objects.currency,t.objects.stopped⟩

def Transit.read (t : Transit) : Option Elsewhere :=
  t.freight.bind fun x => t.other.map (t.terms x)

theorem transit_iff (t : Transit) (a : Elsewhere) :
    t.read = some a ↔ ∃ x y, t.freight = some x ∧ t.other = some y ∧ t.terms x y = a := by
  simp only [Transit.read, Option.bind_eq_some, Option.map_eq_some']
  constructor
  · rintro ⟨x,h,y,k,e⟩
    exact ⟨x,y,h,k,e⟩
  · rintro ⟨x,y,h,k,e⟩
    exact ⟨x,h,y,k,e⟩

structure File where
  original : Contract
  cut : Moment
  seen : Moment
  access : Access
  quotes : List Spot
  findings : List Finding
  route : Option Transit

def relevant (f : File) (p : Pair) (o : Occasion) (e : Finding) :=
  e.objects == p && e.occasion == o && o.time.through e.known && e.known.through f.seen



def confirmed (f : File) (x : Object) (o : Occasion) :=
  let docs := f.findings.filter (relevant f (pair f.original x) o)
  docs.any (fun e => e.result == .yes) && docs.all (fun e => e.result.allows true)

def Applies (f : File) (x : Object) (o : Occasion) (e : Finding) : Prop :=
  e ∈ f.findings ∧ e.objects = pair f.original x ∧ e.occasion = o ∧
  o.time.through e.known = true ∧ e.known.through f.seen = true

def Assessed (f : File) (x : Object) (o : Occasion) : Prop :=
  (∃ e, Applies f x o e ∧ e.result = .yes) ∧
  ∀ e, Applies f x o e → e.result.allows true = true

theorem confirmed_iff (f x o) : confirmed f x o = true ↔ Assessed f x o := by
  have hit (e) : e ∈ f.findings.filter (relevant f (pair f.original x) o) ↔
      Applies f x o e := by
    simp [List.mem_filter, relevant, Applies, and_assoc]
  simp only [confirmed, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, hit,
    beq_iff_eq, Assessed]



theorem sameFinding {f g : File} {x y : Object} {o u : Occasion} {e : Finding}
    (h : Applies f x o e) (k : Applies g y u e) :
    target f.original = target g.original ∧
    f.original.duty.creditor = g.original.duty.creditor ∧
    f.original.duty.debtor = g.original.duty.debtor ∧
    f.original.stopped = g.original.stopped ∧ f.original.currency = g.original.currency ∧
    x = y ∧ o = u := by
  have eq := h.2.1.symm.trans k.2.1
  simp only [pair, Pair.mk.injEq] at eq
  obtain ⟨a,b,c,d,i,j⟩ := eq
  exact ⟨a,b,c,d,i,j,h.2.2.1.symm.trans k.2.2.1⟩

def isRight : Object → Bool
  | .right _ => true
  | _ => false

theorem right_iff (x) : isRight x = true ↔ ∃ k, x = .right k := by
  cases x <;> simp [isRight]

end Dogma.Injury.Replace.MarketObject
