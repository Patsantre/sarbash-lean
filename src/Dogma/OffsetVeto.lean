import Dogma.OffsetFiles
set_option autoImplicit false
namespace Dogma.Offset.Veto

inductive Kind where | life | health | support | alimony | other
  deriving DecidableEq, Repr
inductive Social where | either | recipient
  deriving DecidableEq, Repr
structure Terms where
  byParty : Option Person := none
  onClaim : Option Key := none
  above : Nat := 0
  deriving DecidableEq, Repr

def covers (p : Terms) (s : Statement) :=
  (p.byParty.isNone || p.byParty==some s.fromParty) &&
  (p.onClaim.isNone || p.onClaim==some s.active || p.onClaim==some s.passive) &&
  decide (p.above < s.amount)

theorem covers_iff (p : Terms) (s : Statement) :
    covers p s=true ↔
    (p.byParty=none ∨ p.byParty=some s.fromParty) ∧
    (p.onClaim=none ∨ p.onClaim=some s.active ∨ p.onClaim=some s.passive) ∧
    p.above < s.amount := by
  simp [covers,Bool.and_eq_true,Bool.or_eq_true,or_assoc,and_assoc,Option.isNone_iff_eq_none]

def guards (v : Social) (a b : Kind) :=
  b != .other || (v== .either && a != .other)
theorem guards_iff (v : Social) (a b : Kind) :
    guards v a b=true ↔ b ≠ .other ∨ v=.either ∧ a ≠ .other := by
  simp [guards,Bool.and_eq_true,Bool.or_eq_true]

structure Issue where
  law : Evidence
  contract : Evidence
  scope : Terms := {}
  first : Kind := .other
  second : Kind := .other
  deriving DecidableEq, Repr

def worlds (i : Issue) :=
  i.law.options.bind fun l => i.contract.options.map fun c => (l,c)

theorem worlds_iff (i : Issue) (l c : Bool) :
    (l,c) ∈ worlds i ↔ i.law.allows l=true ∧ i.contract.allows c=true := by
  simp [worlds,Joint.collect,List.mem_map,Evidence.option_iff,and_assoc]

def reject (v : Social) (i : Issue) (s : Statement) (x : Bool × Bool) :=
  x.1 || (x.2 && covers i.scope s) || guards v i.first i.second

def barredBy (v : Social) (i : Issue) (s : Statement) :=
  Evidence.conclude (worlds i) (reject v i s)

theorem choices (v : Social) (i : Issue) (s : Statement) (answer : Bool) :
    (barredBy v i s).allows answer=true ↔
    ∃ l c, i.law.allows l=true ∧ i.contract.allows c=true ∧ reject v i s (l,c)=answer := by
  rw [barredBy,Evidence.conclude_iff]
  constructor
  · rintro ⟨⟨l,c⟩,w,h⟩; exact ⟨l,c,(worlds_iff .. |>.mp w).1,(worlds_iff .. |>.mp w).2,h⟩
  · rintro ⟨l,c,a,b,h⟩; exact ⟨(l,c),(worlds_iff ..).mpr ⟨a,b⟩,h⟩

def qualify (v : Social) (i : Issue) (f : Hearing.File) (x : Bool × Bool) :=
  {f with prohibited:=f.prohibited || reject v i f.d.notice.what x}

def canNet (p : Hearing.Policy) (v : Social) (i : Issue) (f : Hearing.File) (t : Moment) :=
  (worlds i).any fun x => (Hearing.verdict p (qualify v i f x) t).allows true

theorem canNet_iff (p : Hearing.Policy) (v : Social) (i : Issue) (f : Hearing.File) (t : Moment) :
    canNet p v i f t=true ↔ (barredBy v i f.d.notice.what).allows false=true ∧
      f.availableRight.allows true=true ∧ Hearing.Test p f t true := by
  rw [canNet,List.any_eq_true,barredBy,Evidence.conclude_iff]
  have step (x : Bool × Bool) :
      (Hearing.verdict p (qualify v i f x) t).allows true=true ↔
      reject v i f.d.notice.what x=false ∧ f.availableRight.allows true=true ∧ Hearing.Test p f t true := by
    rw [Hearing.possible]
    cases e : reject v i f.d.notice.what x
    · simp [qualify,e]
    · simp [qualify,e,Hearing.Test]
  constructor
  · rintro ⟨w,inw,h⟩;exact ⟨⟨w,inw,((step w).mp h).1⟩,((step w).mp h).2⟩
  · rintro ⟨⟨w,inw,g⟩,h⟩;exact ⟨w,inw,(step w).mpr ⟨g,h⟩⟩

theorem expiredActive (v : Reading) (d : Pair) (t : Moment) (old : barred d.active t=true) :
    available v d t=false := by simp [available,old]
theorem expiredPassive (v : Reading) (d : Pair) (t : Moment) (old : barred d.passive t=true) :
    available v d t=true ↔
      ready d.active t=true ∧ ready d.passive t=true ∧
      d.active.bars.isEmpty=true ∧ d.passive.bars.isEmpty=true ∧
      barred d.active t=false ∧ v.expiry=.author ∧ d.active.b.creditor=d.passive.b.debtor := by
  simp [available,old,Bool.and_eq_true,and_assoc]

end Dogma.Offset.Veto
