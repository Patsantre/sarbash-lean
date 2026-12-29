import Dogma.PledgeExpectationTests
import Dogma.PledgeTenderTests



set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 14000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger.Defense.Tender.Limit
open Denial Promise Inheritance.File
open Reliance (Expectation Term Amendment)
abbrev Condition := Option (Amendment Term)
abbrev Applied := Reliance.Effect Term

def price (e : Applied) (expect n original : Nat) :=
  (Reliance.amount e (min expect (n-original))).map (fun d => n-d)

theorem ordinary (x n loss) :
    price .ordinary x n (n-loss)=some (n-min x loss) ∧
    price .void x n (n-loss)=some (n-min x loss) := by
  simp [price,Reliance.amount]; omega

theorem bounds (e x n old y) (h : old≤n) (u : price e x n old=some y) :
    old≤y ∧ y≤n ∧ n-y≤x ∧ (n-y≤n-old) := by
  cases e with
  | agreed t => cases t <;> simp [price,Reliance.amount] at u <;> omega
  | _ => simp [price,Reliance.amount] at u; omega

structure Test where
  atLoss : Ruling
  atCall : Ruling
  deriving DecidableEq, Repr

def compareAt (i : Input) (v : Timing) (a : On) (b : Nat) (p : Pair)
    (x : Expectation) (e : Applied) : Option Test := do
  let y ← price e x.amount p.nominal p.atLoss
  let z ← price e x.amount p.nominal p.atCall
  return ⟨rule i v a b y,rule i v a b z⟩

theorem compareAt_iff (i v a b p x e t) :
    compareAt i v a b p x e=some t ↔
    ∃ y z, price e x.amount p.nominal p.atLoss=some y ∧
           price e x.amount p.nominal p.atCall=some z ∧
           t=⟨rule i v a b y,rule i v a b z⟩ := by
  cases h : price e x.amount p.nominal p.atLoss <;>
    cases j : price e x.amount p.nominal p.atCall <;> simp [compareAt,h,j,eq_comm]

inductive Reply where
  | paid | whole (why : Denial.Effect) | noTitle | missing | noInterveningPrice
  | determineTerm (term : Applied)
  | assessed (terms : Applied) (both : Test)
  deriving Repr, DecidableEq

def recalculate (l : Lost.Reading) (i : Input) (v : Timing) (a : On) (x : Expectation)
    (term : Condition) (b : Nat) : Outcome → Reply
  | .paid => .paid
  | .released why => .whole why
  | .noRequest => .noTitle
  | .needEvidence => .missing
  | .quoted _ => .noInterveningPrice
  | .alternatives p =>
    if Reliance.binding i x term && !i.facts.waived then
      let e := Reliance.effect l i.facts term
      match compareAt i v a b p x e with
      | none => .determineTerm e
      | some y => .assessed e y
    else .missing

def review (w : From) (l : Lost.Reading) (i : Input) (r : Route)
    (v : Timing) (a : On) (xs : Payments) (x : Expectation) (term : Condition) :=
  (assess w l i r v .whole xs).map fun u =>
    recalculate l i v a x term u.1.account.outstanding u.2

theorem gate (l i v a x term b o e y) :
    recalculate l i v a x term b o=.assessed e y ↔
      ∃ p, o=.alternatives p ∧ Reliance.BoundTo i x term ∧ i.facts.waived=false ∧
        Reliance.effect l i.facts term=e ∧ compareAt i v a b p x e=some y := by
  cases o <;> simp [recalculate,←Reliance.binding_iff]
  rename_i p
  by_cases k : Reliance.binding i x term=true ∧ i.facts.waived=false
  · simp only [k.1,k.2,true_and,if_true]
    cases j : compareAt i v a b p x (Reliance.effect l i.facts term)
    · simp
      rintro rfl
      simp [j]
    · simp
      rintro rfl
      simp [j]
  · rw [if_neg k]
    simp
    intro u d
    exact False.elim (k ⟨u,d⟩)

theorem established (w l i r v a xs x term e t) :
    review w l i r v a xs x term=some (.assessed e t) ↔
    ∃ z p, assess w l i r v .whole xs=some (z,.alternatives p) ∧
      Reliance.BoundTo i x term ∧ i.facts.waived=false ∧ Reliance.effect l i.facts term=e ∧
      compareAt i v a z.account.outstanding p x e=some t := by
  rw [review,Option.map_eq_some']
  constructor
  · rintro ⟨⟨z,o⟩,k,h⟩
    obtain ⟨p,rfl,j⟩ := (gate ..).mp h
    exact ⟨z,p,k,j⟩
  rintro ⟨z,p,k,j⟩
  exact ⟨(z,.alternatives p),k,(gate ..).mpr ⟨p,rfl,j⟩⟩

theorem protectedSums (w l i r v a xs x term e t)
    (k : review w l i r v a xs x term=some (.assessed e t)) :
    afterLoss i xs ∧ ∃ z u, see i r v .whole i.file.payment.move.date xs=some z ∧
      z.why=none ∧ z.claim=some u ∧ u.qty≤z.account.outstanding ∧
      t.atLoss.before≤u.qty ∧ t.atCall.before≤u.qty ∧
      u.qty-t.atLoss.before≤x.amount ∧ u.qty-t.atCall.before≤x.amount ∧
      t.atLoss=rule i v a z.account.outstanding t.atLoss.before ∧
      t.atCall=rule i v a z.account.outstanding t.atCall.before := by
  obtain ⟨z,p,g,_,_,_,j⟩ := (established ..).mp k
  obtain ⟨h,n,_,u,_,c,rfl,d,f,b⟩ := revised _ _ _ _ _ _ _ _ _ g
  obtain ⟨y,z',r,s,rfl⟩ := (compareAt_iff ..).mp j
  have A := bounds _ _ _ _ _ d r
  have B := bounds _ _ _ _ _ f s
  exact ⟨h,z,u,((verified ..).mp g).1,n,c,b,A.2.1,B.2.1,A.2.2.1,B.2.2.1,rfl,rfl⟩

end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger.Defense.Tender.Limit
