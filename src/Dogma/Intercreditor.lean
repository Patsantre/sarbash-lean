import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Rank

inductive Split where
  | priority (cap : Nat)
  | fraction (part whole : Nat)
  deriving Repr, DecidableEq

def Split.legal : Split → Bool
  | .priority _ => true
  | .fraction n d => decide (0 < d ∧ n ≤ d)

def Split.owed : Split → Nat → Nat
  | .priority n, p => min n p
  | .fraction n d, p => p * n / d

theorem priority_iff (n p v : Nat) :
    (Split.priority n).owed p = v ↔ v ≤ n ∧ v ≤ p ∧ (v = p ∨ v = n) := by
  simp [Split.owed]; omega

theorem fraction_iff (a d p v : Nat) (hd : 0 < d) :
    (Split.fraction a d).owed p = v ↔ v*d ≤ p*a ∧ p*a < (v+1)*d := by
  have l := Nat.le_div_iff_mul_le hd (x:=v) (y:=p*a)
  have u := Nat.div_lt_iff_lt_mul hd (y:=v+1) (x:=p*a)
  simp only [← l,← u,Split.owed]
  clear l u
  constructor
  · intro e; rw [e]; exact ⟨Nat.le_refl _,Nat.lt_succ_self _⟩
  · exact fun ⟨a,b⟩ => Nat.le_antisymm (Nat.le_of_lt_succ b) a

structure Pact where
  serial : Key
  junior : Bond
  senior : Bond
  terms : Split
  juniorAssent : Bool
  seniorAssent : Bool
  debtorAssent : Bool
  knows : Bool
  deriving Repr, DecidableEq

def compatible (c : Pact) :=
  c.junior.debtor == c.senior.debtor && c.junior.creditor != c.senior.creditor &&
  c.junior.debtor != c.junior.creditor && c.senior.debtor != c.senior.creditor &&
  c.junior.key != c.senior.key &&
  c.junior.conduct == .doAct && c.senior.conduct == .doAct &&
  c.juniorAssent && c.seniorAssent && c.terms.legal

def quoted (c : Pact) := compatible c && c.junior.object == c.senior.object

def BankPair (c : Pact) :=
  c.junior.debtor = c.senior.debtor ∧ c.junior.creditor ≠ c.senior.creditor ∧
  c.junior.debtor ≠ c.junior.creditor ∧ c.senior.debtor ≠ c.senior.creditor ∧
  c.junior.key ≠ c.senior.key ∧ c.junior.conduct = .doAct ∧ c.senior.conduct = .doAct ∧
  c.juniorAssent = true ∧ c.seniorAssent = true ∧ c.terms.legal = true ∧
  c.junior.object = c.senior.object

theorem quoted_iff (c : Pact) : quoted c = true ↔ BankPair c := by
  simp [BankPair,quoted,compatible,and_assoc]

def side (ps : List Person) (p : Person) := ps.any (· == p)

theorem side_iff (ps : List Person) (p : Person) : side ps p = true ↔ p ∈ ps := by
  simp [side,List.any_eq_true]

def parties (c : Pact) :=
  [c.junior.creditor,c.senior.creditor] ++ (if c.debtorAssent then [c.junior.debtor] else [])

def bound (c : Pact) (p : Person) := quoted c && side (parties c) p

theorem scope_iff (c : Pact) (p : Person) :
    bound c p = true ↔ BankPair c ∧ (p = c.junior.creditor ∨ p = c.senior.creditor ∨
      c.debtorAssent = true ∧ p = c.junior.debtor) := by
  rw [bound,Bool.and_eq_true,quoted_iff,side_iff]
  unfold parties
  split <;> simp_all

theorem debtor_iff (c : Pact) :
    bound c c.junior.debtor = true ↔ BankPair c ∧ c.debtorAssent = true := by
  rw [scope_iff]
  constructor
  · rintro ⟨h,z⟩
    have a := h.2.2.1
    have b := h.2.2.2.1
    rw [← h.1] at b
    exact ⟨h,(z.resolve_left a |>.resolve_left b).1⟩
  · exact fun ⟨h,z⟩ => ⟨h,.inr (.inr ⟨z,rfl⟩)⟩

theorem notice_alone (c : Pact) (know : Bool) (p : Person) :
    bound {c with knows:=know} p = bound c p := rfl



structure Pursuit where
  initiator : Person
  actingThrough : Option Person
  requestedFrom : Person
  underKey : Key
  keep : Nat
  deriving Repr, DecidableEq

def forbidden (c : Pact) (a : Pursuit) :=
  bound c a.initiator && a.initiator == c.junior.creditor &&
  a.requestedFrom == c.junior.debtor && a.underKey == c.junior.key &&
  decide (0<c.junior.units ∧ 0<c.senior.units ∧ c.terms.owed (min c.junior.units a.keep) > 0)

theorem action_iff (c : Pact) (a : Pursuit) :
    forbidden c a = true ↔ BankPair c ∧ a.initiator = c.junior.creditor ∧
    a.requestedFrom = c.junior.debtor ∧ a.underKey = c.junior.key ∧
    0<c.junior.units ∧ 0<c.senior.units ∧ 0 < c.terms.owed (min c.junior.units a.keep) := by
  simp only [forbidden,Bool.and_eq_true,scope_iff,beq_iff_eq,decide_eq_true_eq,and_assoc]
  exact ⟨fun ⟨h,_,u⟩ => ⟨h,u⟩,fun ⟨h,g,u⟩ => ⟨h,.inl g,g,u⟩⟩

def credit (id k amount : Nat) : Bond :=
  ⟨id,2,id,.agreement,10,k,.doAct,.money 1,amount⟩
def pact : Pact :=
  ⟨22,credit 8 30 50,credit 7 20 60,.priority 30,true,true,false,true⟩
def ask : Pursuit := ⟨30,some 31,10,8,40⟩

theorem different :
    quoted pact = true ∧ bound pact 10 = false ∧
    bound {pact with debtorAssent:=true} 10 = true ∧
    quoted {pact with senior:={pact.senior with object:=.thing 9}} = false ∧
    compatible {pact with senior:={pact.senior with object:=.thing 9}} = true ∧
    quoted {pact with senior:={pact.senior with debtor:=11}} = false ∧
    forbidden pact ask = true ∧ forbidden pact {ask with actingThrough:=none} = true ∧
    forbidden pact {ask with initiator:=50} = false ∧
    (Split.fraction 3 4).owed 40 = 30 ∧ (Split.fraction 3 4).owed 20 = 15 ∧
    pact.terms.owed 20 = 20 := by decide

end Dogma.Rank
