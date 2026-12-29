import Dogma.RecoverCost
import Dogma.WritRequests
import Dogma.InternalBalance






set_option autoImplicit false
namespace Dogma.Secondary.RecoverCost
open Triangle Correspondence
open Correspondence.Settlement (posted Admitted charge)

structure File where
  start : Start
  clock : Clock
  p : Payment
  letters : List Answer



structure Terms where
  counter : Nat := 0
  refund : Nat := 0
  gift : Option Replacement.Generosity := none
  deriving Repr, DecidableEq

def donated (t : Terms) :=
  t.gift.any fun g => g.intent && g.assented

theorem donation (t : Terms) :
    donated t = true ↔ ∃ g, t.gift = some g ∧ g.intent = true ∧ g.assented = true := by
  cases h : t.gift <;> simp [donated,h,Option.any]

def check (p : Payment) (f : Flow) (t : Terms) :=
  let a := p.x.file.relation
  decide (t.counter ≤ f.used ∧ t.refund ≤ f.extra) &&
    t.gift.all (fun g => g.performer == a.additional && g.beneficiary == a.debt.debtor &&
      g.debt == a.debt.key) && (!donated t || t.counter == 0)

def TermsFit (p : Payment) (f : Flow) (t : Terms) :=
  let a := p.x.file.relation
  t.counter ≤ f.used ∧ t.refund ≤ f.extra ∧
    (∀ g, t.gift = some g → g.performer = a.additional ∧
      g.beneficiary = a.debt.debtor ∧ g.debt = a.debt.key) ∧
    (donated t = true → t.counter = 0)

theorem checked (p f t) : check p f t = true ↔ TermsFit p f t := by
  cases e : t.gift <;> cases b : donated t <;>
    simp [check,TermsFit,b,e,Option.all,and_assoc]

def view (f : Flow) (t : Terms) : Position :=
  ⟨f.price - (f.old + f.before),f.external,f.paid,f.used,t.counter,t.refund⟩


def Allocated (limit : Nat) (f : Flow) :=
  f.external + f.used = f.price - (f.old + f.before) ∧
  f.used + f.extra = f.paid ∧ f.used ≤ limit ∧
  (f.external = 0 ∨ f.extra = 0 ∨ f.used = limit)

theorem greatest (limit : Nat) (f : Flow) :
    Allocated limit f ↔
    f.used = min limit (min (f.price - (f.old+f.before)) f.paid) ∧
    f.external = f.price - (f.old+f.before) - f.used ∧ f.extra = f.paid - f.used := by
  unfold Allocated
  omega

theorem traced {limit : Nat} {p f t} (a : Allocated limit f) (b : TermsFit p f t) :
    (view f t).Traced := by
  obtain ⟨eq,cash,_⟩ := a
  obtain ⟨v,r,_⟩ := b
  exact ⟨eq,show f.used + t.refund ≤ f.paid by omega,v⟩



def amount (b : Position) := min b.uncovered b.saved

def claim (p : Payment) (t : Terms) (b : Position) : Option Title :=
  if Warning.defaultRoute p.x.file.relation.basis = .recourse ∧
      donated t = false ∧ 0 < amount b then some (title p (amount b))
  else none

def Ordinary (p : Payment) (t : Terms) :=
  (¬ ∃ v, p.x.file.relation.basis = .security v) ∧
  ¬ ∃ g, t.gift = some g ∧ g.intent = true ∧ g.assented = true

theorem ordinary (p t) :
    (Warning.defaultRoute p.x.file.relation.basis = .recourse ∧ donated t = false) ↔
    Ordinary p t := by
  unfold Ordinary
  rw [← donation]
  cases p.x.file.relation.basis <;> simp [Warning.defaultRoute]

theorem amount_eq {b : Position} (h : b.Traced) :
    amount b = b.saved ∧ amount b + b.counter = b.applied ∧
    amount b + b.excess = b.uncovered := by
  obtain ⟨e,_,k,_⟩ := Position.gap h
  unfold amount
  omega


theorem right {p t b} (h : b.Traced) (z : Title) :
    claim p t b = some z ↔ Ordinary p t ∧ z = title p z.amount ∧
      0 < z.amount ∧ z.amount + b.counter = b.applied := by
  obtain ⟨_,eq,_⟩ := amount_eq h
  unfold claim
  constructor
  · split
    · next ok =>
      intro e
      cases Option.some.inj e
      exact ⟨(ordinary ..).mp ⟨ok.1,ok.2.1⟩,rfl,ok.2.2,eq⟩
    · intro e
      contradiction
  · rintro ⟨a,id,pos,qty⟩
    obtain ⟨r,d⟩ := (ordinary ..).mpr a
    have en : amount b = z.amount := by omega
    rw [en,if_pos ⟨r,d,pos⟩,id.symm]

theorem motive {p t b} (h : b.Traced) (c : b.Creditor) (z : Title) :
    claim p t b = some z ↔ Ordinary p t ∧ z = title p z.amount ∧
      0 < z.amount ∧ b.Within z.amount := by
  rw [right h,(Position.argument h c).2.2.1]
  have le := h.2.2
  have eq : z.amount + b.counter = b.applied ↔ z.amount = b.applied - b.counter := by omega
  rw [eq]

structure Quote where
  flow : Flow
  initial : Next
  cost : Position
  recourse : Option Title
  deriving Repr, DecidableEq

def quote (p : Payment) (f : Flow) (t : Terms) : Quote :=
  ⟨f,normal p f,view f t,claim p t (view f t)⟩

def first (d : File) (t : Terms) : Option Quote := do
  let f ← Settlement.balance d.start d.clock d.p d.letters d.p.x.file.relation.debt.units
  if check d.p f t then some (quote d.p f t) else none

def First (d : File) (t : Terms) (q : Quote) :=
  posted d.p d.letters = true ∧
  (∃ r, Admitted d.start d.clock d.p d.letters r ∧
    charge d.p r d.p.x.file.relation.debt.units = q.flow) ∧
  TermsFit d.p q.flow t ∧ q = quote d.p q.flow t

theorem opening (d t q) : first d t = some q ↔ First d t q := by
  simp only [first,bind,Option.bind_eq_some,Settlement.book,
    Settlement.Writ.Requests.gate,checked,Option.some.injEq]
  constructor
  · rintro ⟨f,⟨k,_,a⟩,v,rfl⟩
    exact ⟨k,a,v,rfl⟩
  · rintro ⟨k,a,v,e⟩
    exact ⟨q.flow,⟨k,Nat.le_refl _,a⟩,v,e.symm⟩

theorem base {d t q} (run : first d t = some q) :
    Settlement.balance d.start d.clock d.p d.letters d.p.x.file.relation.debt.units = some q.flow ∧
    Settlement.effect d.start d.clock d.p d.letters = some q.initial ∧
    Allocated d.p.x.demand.what.amount q.flow ∧ q.cost.Traced ∧
    q.cost = view q.flow t ∧ q.recourse = claim d.p t q.cost := by
  obtain ⟨k,a,v,e⟩ := (opening ..).mp run
  have z := (Settlement.book ..).mpr ⟨k,Nat.le_refl _,a⟩
  obtain ⟨_,_,paid,cash,eq,le,cap,_⟩ := Settlement.intact _ _ _ _ _ _ z
  have h : Allocated d.p.x.demand.what.amount q.flow :=
    ⟨by omega,by omega,le,cap⟩
  have init : q.initial = normal d.p q.flow := congrArg Quote.initial e
  have cost : q.cost = view q.flow t := congrArg Quote.cost e
  refine ⟨z,by simp [Settlement.effect,z,init],h,cost.symm ▸ traced h v,cost,?_⟩
  rw [cost]
  exact congrArg Quote.recourse e

theorem firstRight {d t q} (run : first d t = some q) (z : Title) :
    q.recourse = some z ↔
    (∃ u, Settlement.effect d.start d.clock d.p d.letters = some (.recourse u) ∧
      u = title d.p (z.amount + t.counter)) ∧ donated t = false ∧
      0 < z.amount ∧ z = title d.p z.amount := by
  obtain ⟨f,_,_,h,v,e⟩ := base run
  rw [e,right h,← ordinary]
  have c : q.cost.counter = t.counter := congrArg Position.counter v
  have a : q.cost.applied = q.flow.used := congrArg Position.applied v
  rw [c,a]
  constructor
  · rintro ⟨⟨route,g⟩,id,pos,n⟩
    exact ⟨⟨_,(Settlement.recourse ..).mpr ⟨route,_,f,by omega,rfl⟩,by rw [n]⟩,g,pos,id⟩
  · rintro ⟨⟨u,l,rfl⟩,g,pos,id⟩
    obtain ⟨route,y,j,_,eq⟩ := (Settlement.recourse ..).mp l
    have k := Option.some.inj (j.symm.trans f)
    subst y
    exact ⟨⟨route,g⟩,id,pos,congrArg Title.amount eq⟩

theorem surety {d t q} (run : first d t = some q)
    (c : Personal.Transfer.SuretyOutcome.Cover) (z : Personal.Transfer.Result)
    (moved : Settlement.convey c d.start d.clock d.p d.letters = some z) :
    q.recourse = none ∧ q.initial = .security z.successor.units ∧
    z.held = q.cost.held ∧ z.successor.units = q.cost.applied := by
  obtain ⟨r,no,_,_,_,_,f,k,a,l,_⟩ := Settlement.identity _ _ _ _ _ _ moved
  obtain ⟨bal,i,_,_,v,_⟩ := base run
  have eq := Option.some.inj (k.symm.trans bal)
  subst f
  refine ⟨?_,Option.some.inj (i.symm.trans r),by rw [v]; exact l,by rw [v]; exact a⟩
  cases e : q.recourse with
  | none => rfl
  | some u =>
    obtain ⟨w,h,_⟩ := ((firstRight run u).mp e).1
    exact (no w h).elim



def next (d : File) (m : Money) : Payment := {d.p with actual := m}

def advance (limit : Nat) (f : Flow) (m : Money) : Flow :=
  let u := min (limit - f.used) (min f.external m.what.units)
  ⟨f.external,0,0,m.what.units,u,f.external-u,m.what.units-u⟩

def Second (limit : Nat) (f : Flow) (m : Money) (g : Flow) :=
  g.price = f.external ∧ g.old = 0 ∧ g.before = 0 ∧ g.paid = m.what.units ∧
  Allocated (limit - f.used) g

theorem advance_iff (limit f m g) :
    advance limit f m = g ↔ Second limit f m g := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,(greatest ..).mpr ⟨rfl,rfl,rfl⟩⟩
  · obtain ⟨price,old,before,paid,used,external,extra⟩ := g
    simp only [Second,greatest]
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

def follows (d : File) (m : Money) :=
  posted (next d m) d.letters && d.p.actual.time.earlier m.time && d.p.actual.uid != m.uid

def Follows (d : File) (m : Money) :=
  posted (next d m) d.letters = true ∧ d.p.actual.time.earlier m.time = true ∧
  d.p.actual.uid ≠ m.uid

theorem ordered (d m) : follows d m = true ↔ Follows d m := by
  simp [follows,Follows,and_assoc]

def pair (d : File) (m : Money) (t u : Terms) : Option (Quote × Quote) := do
  let a ← first d t
  let g := advance d.p.x.demand.what.amount a.flow m
  if follows d m && check (next d m) g u then
    some (a,quote (next d m) g u)
  else none

def Pair (d : File) (m : Money) (t u : Terms) (a b : Quote) :=
  First d t a ∧ Follows d m ∧ Second d.p.x.demand.what.amount a.flow m b.flow ∧
  TermsFit (next d m) b.flow u ∧ b = quote (next d m) b.flow u

theorem pair_iff (d m t u a b) : pair d m t u = some (a,b) ↔ Pair d m t u a b := by
  simp only [pair,bind,Option.bind_eq_some,Settlement.Writ.Requests.gate,
    Bool.and_eq_true,Option.some.injEq,Prod.mk.injEq,checked,ordered,opening]
  constructor
  · rintro ⟨x,k,⟨h,v⟩,rfl,rfl⟩
    exact ⟨k,h,(advance_iff ..).mp rfl,v,rfl⟩
  · rintro ⟨k,h,z,v,e⟩
    rw [← advance_iff] at z
    refine ⟨a,k,⟨h,?_⟩,rfl,?_⟩
    · rwa [z]
    · rw [z]
      exact e.symm

variable {d : File} {m : Money} {t u : Terms} {a b : Quote}

theorem secondRight (run : pair d m t u = some (a,b)) (z : Title) :
    b.recourse = some z ↔ Ordinary (next d m) u ∧ z = title (next d m) z.amount ∧
      0 < z.amount ∧ z.amount + u.counter = b.flow.used := by
  obtain ⟨_,_,⟨_,_,_,_,al⟩,fit,e⟩ := (pair_iff ..).mp run
  have r := right (p:=next d m) (t:=u) (traced al fit) z
  rw [show b.recourse = claim (next d m) u (view b.flow u) from congrArg Quote.recourse e]
  exact r

theorem chain (run : pair d m t u = some (a,b)) :
    a.cost.Traced ∧ b.cost.Traced ∧ a.cost.held = b.cost.due ∧
    a.cost = view a.flow t ∧ b.cost = view b.flow u ∧
    a.recourse = claim d.p t a.cost ∧ b.recourse = claim (next d m) u b.cost := by
  obtain ⟨k,_,⟨p,l,r,_,j⟩,v,e⟩ := (pair_iff ..).mp run
  obtain ⟨_,_,_,h,c,w⟩ := base ((opening ..).mpr k)
  have cost : b.cost = view b.flow u := congrArg Quote.cost e
  refine ⟨h,cost.symm ▸ traced j v,?_,c,cost,w,?_⟩
  · simp only [cost,c,view,p,l,r,Nat.add_zero,Nat.sub_zero]
  · rw [cost]
    exact congrArg Quote.recourse e

theorem combined {l : Nat} {f g : Flow} (x : Allocated l f)
    (y : Allocated (l - f.used) g) (seq : g.price - (g.old+g.before) = f.external) :
    f.used + g.used + (f.extra + g.extra) = f.paid + g.paid ∧
    min f.price (f.old + f.before) + f.used + g.used + g.external = f.price ∧
    f.used + g.used = min l (min (f.price - (f.old + f.before)) (f.paid + g.paid)) ∧
    f.used + g.used ≤ l := by
  obtain ⟨a,c,k,full⟩ := x
  obtain ⟨b,d,h,rest⟩ := y
  rw [seq] at b
  clear seq
  have lim : f.used + g.used ≤ l := by omega
  refine ⟨by omega,by omega,?_,lim⟩
  rw [←a,←c,←d]
  rcases full with z|z|z
  · omega
  · rcases rest with j|j|j <;> omega
  · omega



theorem conservation (run : pair d m t u = some (a,b)) :
    paidToCreditor d.p = true ∧ paidToCreditor (next d m) = true ∧
    d.p.actual.time.earlier m.time = true ∧ m.time.through d.p.cut = true ∧
    d.p.actual.uid ≠ m.uid ∧
    a.flow.used + b.flow.used + (a.flow.extra + b.flow.extra) =
      d.p.actual.what.units + m.what.units ∧
    min a.flow.price (a.flow.old + a.flow.before) + a.flow.used + b.flow.used +
      b.flow.external = d.p.x.file.relation.debt.units ∧
    a.flow.used + b.flow.used =
      min d.p.x.demand.what.amount (min a.cost.due (d.p.actual.what.units + m.what.units)) ∧
    a.flow.used + b.flow.used ≤ d.p.x.file.relation.bound := by
  obtain ⟨k,⟨h,time,uid⟩,⟨p,l,r,c,j⟩,_⟩ := (pair_iff ..).mp run
  obtain ⟨bal,_,al,_,viewA,_⟩ := base ((opening ..).mpr k)
  obtain ⟨toCred,price,paid,_,_,_⟩ := Settlement.intact _ _ _ _ _ _ bal
  obtain ⟨_,cut,toCred',_⟩ := Settlement.parties _ _ h
  obtain ⟨s,adm,_⟩ := k.2.1
  have cap := (Settlement.availableAmount _ _ _ _ _ adm).2.2.1
  refine ⟨toCred,toCred',time,cut,uid,?_⟩
  rw [viewA]
  simp only [view]
  obtain ⟨cash,stock,sum,le⟩ := combined al j (by rw [l,r,p,Nat.add_zero,Nat.sub_zero])
  rw [paid,c] at cash sum
  exact ⟨cash,stock.trans price,sum,Nat.le_trans le cap⟩

theorem distinctTitles (run : pair d m t u = some (a,b))
    {z w : Title} (x : a.recourse = some z) (y : b.recourse = some w) :
    z.creditor = d.p.x.file.relation.additional ∧
    z.debtor = d.p.x.file.relation.debt.debtor ∧
    z.creditor = w.creditor ∧ z.debtor = w.debtor ∧ z.debt = w.debt ∧
    z.paid = d.p.actual.uid ∧ w.paid = m.uid ∧ z.paid ≠ w.paid ∧
    z.start.earlier w.start = true ∧
    z.amount + w.amount + (t.counter + u.counter) = a.flow.used + b.flow.used := by
  obtain ⟨k,⟨_,time,id⟩,_⟩ := (pair_iff ..).mp run
  obtain ⟨_,_,_,h,v,e⟩ := base ((opening ..).mpr k)
  obtain ⟨_,i,_,n⟩ := (right h _).mp (e.symm.trans x)
  obtain ⟨_,j,_,o⟩ := (secondRight run w).mp y
  rw [v] at n
  simp only [view] at n
  have amounts : z.amount + w.amount + (t.counter + u.counter) = a.flow.used + b.flow.used := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,amounts⟩
  all_goals try rw [i]
  all_goals try rw [j]
  all_goals first | rfl | exact id | exact time





def Describes (p : Payment) (t : Terms) (q : Quote) :=
  TermsFit p q.flow t ∧ q.initial = normal p q.flow ∧ q.cost = view q.flow t ∧
  ∀ z, q.recourse = some z ↔ Ordinary p t ∧ z = title p z.amount ∧
    0 < z.amount ∧ z.amount + t.counter = q.flow.used

theorem describes {limit : Nat} {p : Payment} {q : Quote}
    (alloc : Allocated limit q.flow) :
    Describes p t q ↔ TermsFit p q.flow t ∧ q = quote p q.flow t := by
  constructor
  · rintro ⟨ok,i,k,v⟩
    have ext : ∀ z, q.recourse = some z ↔ claim p t (view q.flow t) = some z :=
      fun z => (v z).trans (right (traced alloc ok) z).symm
    have eq : q.recourse = claim p t (view q.flow t) := by
      cases r : q.recourse with
      | some z => exact ((ext z).mp r).symm
      | none =>
        cases s : claim p t (view q.flow t) with
        | none => rfl
        | some z => exact r.symm.trans ((ext z).mpr s)
    exact ⟨ok,by cases q; simp only [quote,Quote.mk.injEq]; exact ⟨True.intro,i,k,eq⟩⟩
  · rintro ⟨ok,eq⟩
    refine ⟨ok,congrArg Quote.initial eq,congrArg Quote.cost eq,fun z => ?_⟩
    rw [show q.recourse = claim p t (view q.flow t) from congrArg Quote.recourse eq]
    exact right (traced alloc ok) z

def Opening (d : File) (t : Terms) (q : Quote) :=
  posted d.p d.letters = true ∧
  (∃ r, Admitted d.start d.clock d.p d.letters r ∧ q.flow.old = initial d.p r) ∧
  q.flow.price = d.p.x.file.relation.debt.units ∧ q.flow.before = further d.p ∧
  q.flow.paid = d.p.actual.what.units ∧ Allocated d.p.x.demand.what.amount q.flow ∧
  Describes d.p t q

theorem openingFacts (d t q) : first d t = some q ↔ Opening d t q := by
  constructor
  · intro run
    have a := (base run).2.2.1
    obtain ⟨k,⟨r,h,eq⟩,v,e⟩ := (opening ..).mp run
    refine ⟨k,⟨r,h,?_⟩,?_,?_,?_,a,(describes a).mpr ⟨v,e⟩⟩ <;> rw [← eq] <;> rfl
  · rintro ⟨k,⟨r,h,g⟩,p,b,x,a,s⟩
    apply (opening ..).mpr
    refine ⟨k,⟨r,h,?_⟩,(describes a).mp s⟩
    obtain ⟨i,j,l⟩ := (greatest ..).mp a
    have e : q.flow = ⟨q.flow.price,q.flow.old,q.flow.before,q.flow.paid,
      q.flow.used,q.flow.external,q.flow.extra⟩ := rfl
    conv => rhs; rw [e]
    rw [j,l,i,g,p,b,x]
    rfl

theorem pairFacts (d m t u a b) : pair d m t u = some (a,b) ↔
    Opening d t a ∧ Follows d m ∧ Second d.p.x.demand.what.amount a.flow m b.flow ∧
    Describes (next d m) u b := by
  rw [pair_iff,←openingFacts,opening]
  constructor
  · rintro ⟨k,h,g,j⟩
    exact ⟨k,h,g,(describes g.2.2.2.2).mpr j⟩
  · rintro ⟨k,h,g,j⟩
    exact ⟨k,h,g,(describes g.2.2.2.2).mp j⟩

end Dogma.Secondary.RecoverCost
