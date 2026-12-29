import Dogma.AmountBridge



set_option autoImplicit false
namespace Dogma.Destination

structure Entry where
  bond : Bond
  born : Nat
  due : Option Nat
  secured : Bool
  deriving Repr, DecidableEq

structure Payment where
  id : Key
  whenPaid : Moment
  payer : Person
  payee : Person
  object : Object
  units : Nat
  deriving Repr, DecidableEq

def principal : List Entry → Nat
  | [] => 0
  | e::es => e.bond.units + principal es

def distinct : List Entry → Bool
  | [] => true
  | e::es => es.all (fun z => e.bond.key != z.bond.key) && distinct es

inductive Unique : List Entry → Prop
  | nil : Unique []
  | add {e : Entry} {es : List Entry} (other : ∀ z ∈ es, e.bond.key ≠ z.bond.key)
      (tail : Unique es) : Unique (e::es)

theorem distinct_iff (es : List Entry) : distinct es = true ↔ Unique es := by
  induction es with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons e es ih =>
    simp only [distinct,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ih]
    exact ⟨fun h => .add h.1 h.2,fun h => by cases h with | add x y => exact ⟨x,y⟩⟩

theorem Unique.key {es : List Entry} (h : Unique es) {a b : Entry}
    (i : a ∈ es) (j : b ∈ es) (same : a.bond.key = b.bond.key) : a = b := by
  induction h with
  | nil => cases i
  | add other _ ih =>
    rcases List.mem_cons.mp i with rfl|l <;> rcases List.mem_cons.mp j with rfl|r
    · rfl
    · exact False.elim (other _ r same)
    · exact False.elim (other _ l same.symm)
    · exact ih l r

def fits (p : Payment) (e : Entry) :=
  e.bond.debtor == p.payer && e.bond.creditor == p.payee &&
  e.bond.conduct == .doAct && e.bond.object == p.object &&
  decide (0 < e.bond.units) && decide (e.born ≤ p.whenPaid.day) &&
  (e.due.map fun d => decide (e.born ≤ d)).getD true

def sameKind (p : Payment) (es : List Entry) :=
  p.payer != p.payee && decide (1 < es.length) && distinct es && es.all (fits p)

def enoughToAsk (p : Payment) (es : List Entry) :=
  sameKind p es && decide (0 < p.units) && decide (p.units < principal es)

def Pool (p : Payment) (es : List Entry) := p.payer ≠ p.payee ∧ 1 < es.length ∧
  Unique es ∧ ∀ e ∈ es, Owes e.bond p.payer p.payee .doAct p.object e.bond.units ∧
    0 < e.bond.units ∧ e.born ≤ p.whenPaid.day ∧ ∀ d, e.due = some d → e.born ≤ d

theorem pool_iff (p : Payment) (es : List Entry) : sameKind p es = true ↔ Pool p es := by
  have z (e : Entry) : fits p e = true ↔
      Owes e.bond p.payer p.payee .doAct p.object e.bond.units ∧
      0 < e.bond.units ∧ e.born ≤ p.whenPaid.day ∧ ∀ d, e.due = some d → e.born ≤ d := by
    unfold fits
    cases e.due <;> simp [Owes,and_assoc]
  simp only [Pool,sameKind,Bool.and_eq_true,bne_iff_ne,distinct_iff,List.all_eq_true,z,
    decide_eq_true_eq,and_assoc]

theorem applies_iff (p : Payment) (es : List Entry) : enoughToAsk p es = true ↔
    Pool p es ∧ 0 < p.units ∧ p.units < principal es := by
  simp [enoughToAsk,pool_iff,and_assoc]

inductive Form where | document | oral | conduct | unexpressed
  deriving Repr, DecidableEq
structure Message where
  payment : Key
  byWhom : Person
  toWhom : Person
  forKey : Key
  mode : Form
  sent : Moment
  persisted : Evidence := .yes
  prompt : Evidence := .yes
  heard : Evidence := .yes
  followed : Evidence := .yes
  deriving Repr, DecidableEq



structure Knowledge where
  persisted : Bool
  prompt : Bool
  heard : Bool
  followed : Bool
  deriving Repr, DecidableEq

def completions (m : Message) :=
  m.persisted.options.bind fun a => m.prompt.options.bind fun b =>
    m.heard.options.bind fun c => m.followed.options.map fun d => Knowledge.mk a b c d

def Possible (m : Message) (k : Knowledge) :=
  m.persisted.allows k.persisted = true ∧ m.prompt.allows k.prompt = true ∧
  m.heard.allows k.heard = true ∧ m.followed.allows k.followed = true

theorem completions_iff (m : Message) (k : Knowledge) :
    k ∈ completions m ↔ Possible m k := by
  cases k
  simp only [completions,Joint.collect,List.mem_map,Evidence.option_iff,Knowledge.mk.injEq,Possible]
  constructor
  · rintro ⟨_,a,_,b,_,c,_,d,rfl,rfl,rfl,rfl⟩
    exact ⟨a,b,c,d⟩
  · exact fun ⟨a,b,c,d⟩ => ⟨_,a,_,b,_,c,_,d,rfl,rfl,rfl,rfl⟩

structure View where
  early : Bool := false
  receipt : Bool := true
  compliance : Bool := false
  deriving Repr, DecidableEq

def quotation : View := {receipt:=false}
def explanation : View := {early:=true}
def strong : View := {early:=true,compliance:=true}

def anchored (p : Payment) (es : List Entry) (m : Message) :=
  m.payment == p.id && m.byWhom == p.payer && m.toWhom == p.payee &&
  m.mode != .unexpressed && es.any (fun e => m.forKey == e.bond.key)

def timely (v : View) (p : Payment) (m : Message) (k : Knowledge) :=
  m.sent == p.whenPaid || (m.sent.earlier p.whenPaid && v.early && k.persisted) ||
  (p.whenPaid.earlier m.sent && k.prompt)

def chosen (v : View) (p : Payment) (es : List Entry) (m : Message) (k : Knowledge) :=
  anchored p es m && timely v p m k && (!v.receipt || k.heard) && (!v.compliance || k.followed)

def Manifest (v : View) (p : Payment) (es : List Entry) (m : Message) (k : Knowledge) :=
  m.payment = p.id ∧ m.byWhom = p.payer ∧ m.toWhom = p.payee ∧ m.mode ≠ .unexpressed ∧
  (∃ e ∈ es, m.forKey = e.bond.key) ∧
  (m.sent = p.whenPaid ∨
   (m.sent.earlier p.whenPaid = true ∧ v.early = true ∧ k.persisted = true) ∨
   (p.whenPaid.earlier m.sent = true ∧ k.prompt = true)) ∧
  (v.receipt = true → k.heard = true) ∧ (v.compliance = true → k.followed = true)

theorem chosen_iff (v : View) (p : Payment) (es : List Entry) (m : Message) (k : Knowledge) :
    chosen v p es m k = true ↔ Manifest v p es m k := by
  have imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
    cases x <;> simp
  simp only [chosen,Manifest,anchored,timely,Bool.and_eq_true,imp,beq_iff_eq,bne_iff_ne,
    List.any_eq_true,Bool.or_eq_true,and_assoc,or_assoc]

def implied (v : View) (p : Payment) (es : List Entry) (m : Message) :=
  Evidence.conclude (completions m) (chosen v p es m)

theorem possible_iff (v : View) (p : Payment) (es : List Entry) (m : Message) :
    (implied v p es m).allows true = true ↔
    ∃ k, Possible m k ∧ Manifest v p es m k := by
  simp only [implied,Evidence.conclude_iff,completions_iff,chosen_iff]

theorem binding_iff (v : View) (p : Payment) (es : List Entry) (m : Message) :
    implied v p es m = .yes ↔
    (∃ k, Possible m k) ∧ ∀ k, Possible m k → Manifest v p es m k := by
  simp only [implied,Evidence.certain_iff,completions_iff,chosen_iff]



def violation (p : Payment) (es : List Entry) (m : Message) (k : Knowledge) :=
  enoughToAsk p es && decide (k ∈ completions m) && chosen explanation p es m k &&
    es.any (fun e => e.bond.key==m.forKey && decide (e.born≤m.sent.day)) && !k.followed

theorem duty_iff (p : Payment) (es : List Entry) (m : Message) (k : Knowledge) :
    violation p es m k = true ↔
      Pool p es ∧ 0<p.units ∧ p.units<principal es ∧ Possible m k ∧
      Manifest explanation p es m k ∧ (∃ e ∈ es, e.bond.key=m.forKey ∧ e.born≤m.sent.day) ∧
      k.followed = false := by
  simp [violation,applies_iff,completions_iff,chosen_iff,List.any_eq_true,and_assoc]

end Dogma.Destination
