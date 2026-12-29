import Dogma.RiskCreditors
import Dogma.RiskCauses
import Dogma.RiskRecovery



set_option autoImplicit false
namespace Dogma.Indemnify.Dossier.Group.SaleFile
open Sale.Document (Instrument Ledger account)

structure Signed where
  original : Instrument
  coverage : Term
  confirmed : Evidence
  deriving Repr, DecidableEq

structure File where
  agreement : Signed
  evidence : Option Claim
  terms : Term
  facts : Sale.Case
  fromBreach : Evidence
  date : Window
  payments : List (Item Delivery)
  recovery : Recovery.File
  deriving Repr, DecidableEq

def scopeAgrees (t : Term) (c : Sale.Case) :=
  match t.scope with
  | .prior d => d==c.sale.acquired
  | _ => true
def admissible (f : File) :=
  let c := f.facts
  f.agreement.confirmed==Evidence.yes && f.agreement.coverage==f.terms &&
    f.terms.text==c.terms && scopeAgrees f.terms c &&
    Sale.Document.matchesSale f.agreement.original c &&
    statedGroup f.terms c.base c.incident f.date c.report &&
    Sale.eligibleLoss f.date c && Sale.select f.date c none==some c.loss &&
    Recovery.supportedBy f.date c.terms c.loss f.payments f.recovery &&
    matching f.date.attribution c.terms c.incident c.loss && f.fromBreach != Evidence.conflict

def rows (f : File) : List Causes.Row := [⟨f.facts.loss,f.fromBreach⟩]
def claimValue (f : File) (g : Causes.Groups) :=
  decideOn f.terms f.facts.base f.facts.incident f.date f.facts.report f.evidence g.covered

def allowed (f : File) (d : Option Survival.Resolution) (x : Survival.Exception) :=
  (Causes.variants (rows f)).bind fun g =>
    (Survival.states f.facts.terms f.date d).map fun k =>
      (g,k,if Survival.effect x k then claimValue f g else some 0)

def paid (f : File) := volume (obligation f.facts.terms 0) f.date.cut f.payments

def run (f : File) (d : Option Survival.Resolution) (x : Survival.Exception) :=
  if admissible f then
    some (paid f,(allowed f d x).map fun r => (r.1,r.2.1,r.2.2.map (account (paid f))))
  else none

theorem consistent (f d x n rs) (h : run f d x=some (n,rs)) :
    f.agreement.coverage=f.terms ∧ f.terms.text=f.facts.terms ∧
    (∀ u, f.terms.scope=.prior u → u=f.facts.sale.acquired) ∧
    Sale.Document.matchesSale f.agreement.original f.facts=true ∧
    Sale.Document.recorded f.date f.facts f.payments=some n := by
  cases m : admissible f <;> simp [run,m] at h
  obtain ⟨rfl,_⟩ := h
  simp only [admissible,Bool.and_eq_true,beq_iff_eq,and_assoc] at m
  obtain ⟨_,a,b,c,k,t,_,_,u,_⟩ := m
  refine ⟨a,b,?_,k,?_⟩
  · intro y s;simpa [scopeAgrees,s] using c
  simp only [statedGroup,Bool.and_eq_true] at t
  have z := t.2
  simp only [stated,Bool.and_eq_true] at z
  simp only [Recovery.supportedBy,Bool.and_eq_true,and_assoc] at u
  have a1 : Sale.Document.confirmed f.date f.facts f.payments=true := by
    simp only [Sale.Document.confirmed,Bool.and_eq_true,and_assoc]
    exact ⟨z.2,u.2.2.1,u.2.2.2.2.2.1⟩
  simp [Sale.Document.recorded,a1,paid]

theorem evaluation (f d x n rs) (h : run f d x=some (n,rs)) (g k z) :
    (g,k,z) ∈ rs ↔ Causes.Allocation (rows f) g ∧
    k ∈ Survival.states f.facts.terms f.date d ∧
    z=(if Survival.effect x k then claimValue f g else some 0).map (account n) := by
  cases m : admissible f <;> simp [run,m] at h
  obtain ⟨rfl,rfl⟩ := h
  simp only [allowed,List.mem_map,Joint.collect,Causes.every,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨y,u,t,v,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨u,v,rfl⟩
  rintro ⟨u,v,rfl⟩
  exact ⟨_,⟨g,u,k,v,rfl⟩,rfl,rfl,rfl⟩

theorem standing (f d x n rs) (h : run f d x=some (n,rs)) (g k z)
    (l : (g,k,some z) ∈ rs) (u : 0<z.granted) :
    Survival.effect x k=true ∧ selected f.terms f.date f.facts.report f.evidence=.yes ∧
    Causes.Allocation (rows f) g ∧ claimValue f g=some z.granted ∧
    z.used+z.remains=z.granted ∧ z.used+z.surplus=n := by
  obtain ⟨p,_,r⟩ := (evaluation _ _ _ _ _ h _ _ _).mp l
  cases b : Survival.effect x k
  · simp [b] at r;subst z;exact False.elim ((Nat.lt_irrefl 0) u)
  cases a : claimValue f g <;> simp [b,a] at r
  subst z
  have j := (Group.positive f.terms f.facts.base f.facts.incident f.date f.facts.report f.evidence g.covered _ u).mp a
  exact ⟨rfl,j.2.2.1,p,rfl,(Sale.Document.balance _ _).1,(Sale.Document.balance _ _).2.1⟩
end Dogma.Indemnify.Dossier.Group.SaleFile
