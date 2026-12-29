import Dogma.SpecificAuthority
import Dogma.Unilateral
set_option autoImplicit false
namespace Dogma.Unilateral




def target (q : Question) (b : Bond) (n : Nat) : Origin.Specific.Scope :=
  ⟨q.c.first.id,some b,.replacePrice n⟩
def kind : Ground → Origin.Specific.Source
  | .agreement => .contract
  | _ => .statute

structure PriceTerm where
  original : Bond
  source : Ground
  limit : Faith.Authority
  deriving DecidableEq, Repr

def leaseFor (q : Question) (b : Bond) :=
  b.deal==q.c.deal && b.debtor==q.c.second.id && b.creditor==q.c.first.id &&
  b.basis==.agreement && b.conduct==.doAct && b.debtor != b.creditor &&
  Origin.money b.object && decide (0<b.units)


def permits (v : Reading) (q : Question) (p : PriceTerm) (n : Nat) :=
  if leaseFor q p.original=true ∧ 0<n ∧ n ≠ p.original.units ∧ p.source ∈ grounds v q ∧ q.act=.alter ∧ Faith.within p.limit n=true then
    [Origin.Specific.Power.mk (kind p.source) (target q p.original n)]
  else []

def propose (v : Reading) (q : Question) (b : Bond) (p : PriceTerm) (n : Nat)
    (risk : Evidence) :=
  if leaseFor q b && decide (0<n ∧ n ≠ b.units) && b==p.original &&
      decide (p.source ∈ grounds v q) && q.act==.alter && Faith.within p.limit n then
    some ({b with units:=n},risk)
  else none

theorem propose_iff (v q b p n risk a) :
    propose v q b p n risk=some a ↔
    b.deal=q.c.deal ∧ b.debtor=q.c.second.id ∧ b.creditor=q.c.first.id ∧
    b.basis=.agreement ∧ b.conduct=.doAct ∧ b.debtor≠b.creditor ∧
    Origin.money b.object=true ∧ 0<b.units ∧ 0<n ∧ n ≠ b.units ∧ b=p.original ∧
    Power v q p.source ∧ q.act=.alter ∧ Faith.within p.limit n=true ∧
    a=({b with units:=n},risk) := by
  have gate (test : Bool) (out : Bond × Evidence) :
      (if test then some out else none)=some a ↔ test=true ∧ a=out := by
    cases test <;> simp [eq_comm (a:=a)]
  simp only [propose,gate,leaseFor,Bool.and_eq_true,grounds_iff,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,and_assoc]

def faith (q : Question) :=
  Faith.duty ⟨q.c.deal,q.c.first.id,q.c.second.id,.obligation⟩
    Faith.writer .varying q.c.first.id q.c.second.id .regard

theorem alsoDuty (v q b p n risk a) (h : propose v q b p n risk=some a) :
    faith q=true ∧
    Origin.Specific.perform (permits v q p n) (target q b n)=some (.altered a.1) ∧
    a.2=risk ∧ (raiseRent v q p.limit n risk).1=true := by
  have ok : leaseFor q b=true := by
    unfold propose at h
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true] at ok
      exact ok.1.1.1.1.1
    · contradiction
  obtain ⟨_,d,c,_,actCash,diff,m,oldPos,pos,ne,orig,k,act,lim,rfl⟩ := (propose_iff ..).mp h
  have s : q.c.first.id≠q.c.second.id := by rw [←c,←d];exact Ne.symm diff
  refine ⟨by simp [faith,Faith.duty_iff,Faith.Counterparts,Faith.writer,Faith.Covered,s],?_,rfl,
    (price_iff ..).mpr ⟨⟨_,k⟩,act,lim⟩⟩
  apply (Origin.Specific.price ..).mpr
  have j : ⟨kind p.source,target q b n⟩ ∈ permits v q p n := by
    simp [permits,←orig,ok,pos,ne,(grounds_iff ..).mpr k,act,lim]
  refine ⟨diff,Or.inr c.symm,?_,m,actCash,oldPos,pos,ne⟩
  cases g : kind p.source <;> rw [g] at j <;> first | exact Or.inl j | exact Or.inr j

theorem sameDecision (v q b p n risk) :
    Origin.Specific.perform (permits v q p n) (target q b n)=some (.altered {b with units:=n}) ↔
    propose v q b p n risk=some ({b with units:=n},risk) := by
  constructor
  · intro h
    obtain ⟨_,_,allow,_,_⟩ := (Origin.Specific.price ..).mp h
    unfold permits at allow
    split at allow
    · next h =>
      obtain ⟨lease,pos,ne,g,a,lim⟩ := h
      have id : b=p.original := by
        rcases allow with e|e <;> simp [target] at e <;> exact e.2
      subst b
      simp [propose,lease,pos,ne,g,a,lim]
    · simp at allow
  · intro h
    exact (alsoDuty _ _ _ _ _ _ _ h).2.1

theorem unchangedScope (v q b) (p : PriceTerm) (n risk) (h : b≠p.original) :
    propose v q b p n risk=none := by
  simp [propose,h]

def rentDebt : Bond := ⟨3,7,1,.agreement,20,10,.doAct,.money 1,100⟩
def sole := {variation with c:={variation.c with second:=variation.c.first}}
def exampleRate (q : Question) (b := rentDebt) (r := Evidence.yes) (l := Faith.Authority.open) :=
  propose .notAll q b ⟨rentDebt,.agreement,l⟩ 110 r

def permittedPrice (b : Bond) (n : Nat) :=
  Origin.Specific.perform (permits .notAll variation ⟨b,.agreement,.band 90 110⟩ n)
    (target variation b n)

theorem boundPower :
    permittedPrice {rentDebt with deal:=8} 110=none ∧
    permittedPrice rentDebt 90=some (.altered {rentDebt with units:=90}) ∧
    permittedPrice rentDebt 110=some (.altered {rentDebt with units:=110}) ∧
    permittedPrice rentDebt 100=none ∧ permittedPrice rentDebt 111=none ∧ permittedPrice rentDebt 89=none := by decide

theorem twoParties :
    raiseRent .notAll sole .open 110 .yes=(false,.yes) ∧ faith sole=false ∧
    exampleRate sole {rentDebt with debtor:=10}=none ∧
    exampleRate variation=some ({rentDebt with units:=110},.yes) ∧
    exampleRate variation rentDebt .no=some ({rentDebt with units:=110},.no) ∧
    exampleRate variation rentDebt .unknown=some ({rentDebt with units:=110},.unknown) ∧
    exampleRate variation rentDebt .yes (.band 50 100)=none ∧
    exampleRate lease=none ∧
    exampleRate {variation with lawsAndTerms:=[⟨7,20,.alter,.agreement⟩]}=none ∧
    exampleRate variation {rentDebt with key:=4}=none ∧
    exampleRate variation {rentDebt with object:=.money 2}=none ∧
    exampleRate variation {rentDebt with units:=90}=none ∧
    propose .notAll variation rentDebt ⟨rentDebt,.code,.open⟩ 110 .no=none ∧
    propose .notAll variation {rentDebt with key:=4} ⟨{rentDebt with key:=4},.agreement,.open⟩ 110 .no=
      some ({rentDebt with key:=4,units:=110},.no) ∧
    exampleRate variation {rentDebt with deal:=8}=none ∧
    exampleRate variation {rentDebt with creditor:=30}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Unilateral
