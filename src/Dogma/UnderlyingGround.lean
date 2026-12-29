import Dogma.MainProtection
import Dogma.Rescue
import Dogma.Edict

set_option autoImplicit false





namespace Dogma.Backing.UnderlyingGround
open Dogma.Backing.Main



structure Rule where
  law : Key
  reading : Origin.Reading
  reference : Origin.Reference
  trigger : Key
  object : Object
  rate : Nat
  deriving DecidableEq, Repr

structure Incident where
  law : Key
  kind : Key
  claim : Key
  debtor : Person
  creditor : Person
  count : Nat
  deriving DecidableEq, Repr




structure Act where
  number : Key
  issuer : Edict.Issuer
  empowered : Bool
  issued : Moment
  deriving DecidableEq, Repr

structure DealTerms where
  claim : Key
  terms : Dogma.Demand
  action : Origin.Action
  deriving DecidableEq, Repr

inductive Cause where
  | statute (rule : Rule) (event : Option (Item Incident))
  | act (rule : Rule) (act : Act) (event : Option (Item Incident))
  | transaction (deed : Item DealTerms)
  | expenses (history : Rescue.File)
  | reward (history : Rescue.File)
  deriving DecidableEq, Repr

def byRule (x : File) (r : Rule) (g : Ground) (i : Item Incident) : Bool :=
  i.what.law == r.law && i.what.kind == r.trigger && i.time == x.start &&
  Origin.other r.reading r.reference &&
  x.bond == ⟨i.what.claim,i.deal,i.uid,g,i.what.debtor,i.what.creditor,
    .doAct,r.object,r.rate * i.what.count⟩

def Application (x : File) (r : Rule) (g : Ground) (i : Item Incident) : Prop :=
  i.what.law = r.law ∧ i.what.kind = r.trigger ∧ i.time = x.start ∧
  (r.reference = .code ∨ (r.reading = .explanation ∧ r.reference = .otherLaw)) ∧
  x.bond.key = i.what.claim ∧ x.bond.deal = i.deal ∧ x.bond.source = i.uid ∧
  x.bond.basis = g ∧ Owes x.bond i.what.debtor i.what.creditor .doAct r.object
    (r.rate * i.what.count)

theorem byRule_iff (x r g i) : byRule x r g i = true ↔ Application x r g i := by
  unfold byRule Application Owes
  cases x.bond
  simp [Origin.other_iff,and_assoc]

def found (x : File) : Cause → Bool
  | .statute r e => e.any (byRule x r .statute)
  | .act r a e => a.number == x.bond.source && a.issuer.power != .privateActor && a.empowered &&
      a.issued.through x.start && e.any (fun i => byRule x r (.derived i.uid) i)
  | .transaction d => d.uid == x.bond.source && d.deal == x.bond.deal &&
      d.time == x.start && d.what.claim == x.bond.key && x.bond.matches d.what.terms &&
      Origin.introduction d.what.action x.bond
  | .expenses h => h.cutoff == x.start && h.back.map Rescue.Reunion.returned == some x.start &&
      Rescue.expenses h == some x.bond
  | .reward h => h.cutoff == x.start && h.discovered.map Rescue.Finding.found == some x.start &&
      Rescue.reward h == some x.bond

def Founded (x : File) : Cause → Prop
  | .statute r e => ∃ i, e = some i ∧ Application x r .statute i
  | .act r a e => a.number = x.bond.source ∧ a.issuer.power ≠ .privateActor ∧ a.empowered = true ∧
      a.issued.through x.start = true ∧ ∃ i, e = some i ∧ Application x r (.derived i.uid) i
  | .transaction d => d.uid = x.bond.source ∧ d.deal = x.bond.deal ∧
      d.time = x.start ∧ d.what.claim = x.bond.key ∧ x.bond.answer = d.what.terms ∧
      Origin.Formation d.what.action x.bond
  | .expenses h => h.cutoff = x.start ∧ h.back.map Rescue.Reunion.returned = some x.start ∧
      Rescue.Costs h x.bond
  | .reward h => h.cutoff = x.start ∧ h.discovered.map Rescue.Finding.found = some x.start ∧
      Rescue.Earned h x.bond

theorem found_iff (x c) : found x c = true ↔ Founded x c := by
  cases c with
  | statute r e => cases e <;> simp [found,Founded,Option.any,byRule_iff]
  | act r a e => cases e <;> simp [found,Founded,Option.any,byRule_iff,and_assoc]
  | transaction d => simp [found,Founded,exact_request,Origin.intro_iff,and_assoc]
  | expenses h => simp [found,Founded,Rescue.costs_iff,and_assoc]
  | reward h => simp [found,Founded,Rescue.reward_iff,and_assoc]


def regular (x : File) :=
  x.bond.debtor != x.bond.creditor && decide (0 < x.bond.units) &&
  x.start.through x.due && x.start.through x.cut && Trace.ordered x.events &&
  x.events.all (fun e => !x.bond.direct e || x.start.through e.time)

def Regular (x : File) :=
  x.bond.debtor ≠ x.bond.creditor ∧ 0 < x.bond.units ∧
  x.start.through x.due = true ∧ x.start.through x.cut = true ∧
  Trace.Admissible x.events ∧
  ∀ e ∈ x.events, Qualifies x.bond e → x.start.through e.time = true

theorem regular_iff (x) : regular x = true ↔ Regular x := by
  simp only [regular,Regular,Bool.and_eq_true,bne_iff_ne,Trace.ordered_iff,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,and_assoc,←direct_iff]
  have h (a b : Bool) : ((!a) = true ∨ b = true) ↔ (a = true → b = true) := by
    cases a <;> simp
  simp only [h]

theorem agreement_iff (x) : ready x = true ↔ x.bond.basis = .agreement ∧ Regular x :=
  ready_iff x




inductive Scope where
  | full
  | disputed (part : Key) (units : Nat) (included : Evidence)
  deriving DecidableEq, Repr

def amounts (b : Bond) : Scope → List Nat
  | .full => [b.units]
  | .disputed _ m e =>
      if 0 < m ∧ m ≤ b.units then e.options.map (fun k => if k then b.units else b.units - m)
      else []

def Amount (b : Bond) : Scope → Nat → Prop
  | .full, n => n = b.units
  | .disputed _ m e, n =>
    0 < m ∧ m ≤ b.units ∧
      ((e.allows true = true ∧ n = b.units) ∨ (e.allows false = true ∧ n + m = b.units))

theorem amounts_iff (b s n) : n ∈ amounts b s ↔ Amount b s n := by
  cases s with
  | full => simp [amounts,Amount]
  | disputed id m e =>
    by_cases h : 0 < m ∧ m ≤ b.units
    · simp only [amounts,if_true,List.mem_map,Evidence.option_iff,Amount,h.1,h.2,true_and]
      constructor
      · rintro ⟨k,hk,rfl⟩
        cases k
        · exact .inr ⟨hk,Nat.sub_add_cancel h.2⟩
        · exact .inl ⟨hk,rfl⟩
      · rintro (⟨hk,rfl⟩|⟨hk,hx⟩)
        · exact ⟨true,hk,rfl⟩
        · exact ⟨false,hk,by simp [← hx]⟩
    · simp only [amounts,if_neg h,Amount,List.not_mem_nil, false_iff]
      exact fun t => h ⟨t.1,t.2.1⟩

theorem within (b s n) (h : Amount b s n) : n ≤ b.units := by
  cases s <;> simp only [Amount] at h <;> omega



def sized (x : File) (n : Nat) : File := {x with bond := {x.bond with units := n}}

theorem sameReceipts (x : File) (n k : Nat) :
    Received (sized x n).bond x.cut x.events k ↔ Received x.bond x.cut x.events k := by
  rw [←received_iff,←received_iff]
  suffices ∀ es, volume (sized x n).bond x.cut es = volume x.bond x.cut es by rw [this]
  intro es
  induction es with
  | nil => rfl
  | cons e es ih => rw [volume,volume,ih]; rfl

end Dogma.Backing.UnderlyingGround
