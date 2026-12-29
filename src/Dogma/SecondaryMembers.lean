import Dogma.SecondaryCapital
import Dogma.SecondaryPrefixLimits




set_option autoImplicit false
namespace Dogma.Secondary.Means.Instant.Presentation.Members
open Capital

inductive OnDate where
  | atBirth | whenAsked
  deriving Repr, DecidableEq

structure Company where
  charter : Charter
  acceptedFrom : Moment
  holds : Evidence
  facts : Facts
  history : History
  bank : Bank
  tape : List Entry

def clock (v : OnDate) (a : Company) (d : Demand) :=
  match v with
  | .atBirth => a.facts.birth
  | .whenAsked => d.time

def seen (a : Company) (d : Demand) := a.tape.filter (fun e => e.time.through d.time)
def sameDebt (a : Company) (x : Entry) :=
  x.deal==a.facts.principal.b.deal && x.what.forKey==a.facts.principal.b.key

def acceptable (a : Company) (d : Demand) (e : Entry) :=
  let h := visibleHistory a.history d.time
  e.uid != d.uid && e.time.earlier d.time && e.uid != h.request.uid && e.time != h.request.time &&
    h.answer.all (fun y => e.uid != y.uid && e.time != y.time && some e.time != y.what.received) &&
    ((sameDebt a e && a.facts.principal.b.direct e && a.facts.birth.through e.time) ||
      (a.acceptedFrom.through e.time && fits a.charter d.time e))

def packet (v : OnDate) (a : Company) (d : Demand) : Docket :=
  {facts:=a.facts,history:=a.history,bank:=a.bank,
   relation:=relation a.charter a.facts.principal.b d.what.against (clock v a d) (seen a d),
   entries:=((seen a d).filter (sameDebt a)).map
     (fun e => ⟨e.uid,e.deal,e.time,.payment e.what⟩)}

def coherent (a : Company) (d : Demand) :=
  a.acceptedFrom.through a.charter.begins && a.charter.begins.through a.facts.birth &&
    a.facts.birth.through a.history.request.time &&
    a.history.request.time.earlier d.time && a.holds==.yes && a.facts.right==.yes &&
    (seen a d).all (acceptable a d)

def ground (v : OnDate) (a : Company) (d : Demand) :=
  if coherent a d then
    covered a.charter a.facts.principal.b d.what.against (clock v a d) (seen a d) true
  else none

inductive Finding where
  | outside
  | inside (x : Prefix.Outcome)
  deriving Repr, DecidableEq

def inquire (v : OnDate) (law : View) (a : Company) (d : Demand) : Option Finding := do
  let b ← ground v a d
  if !b then some .outside else (Prefix.reviewAt law (packet v a d) d a.holds).map Finding.inside

theorem applies (v a d) : ground v a d=some true ↔
    coherent a d=true ∧
    Valid a.charter a.facts.principal.b (clock v a d) (seen a d) ∧
    d.what.against≠a.facts.principal.b.creditor ∧ d.what.against∈a.charter.owners ∧
    Capital.total a.charter (clock v a d) (seen a d)<a.charter.nominal := by
  cases k : coherent a d <;> simp [ground,k,atCut,money]

theorem decided (v law a d r) :
    inquire v law a d=some (.inside r) ↔
    ground v a d=some true ∧ Prefix.reviewAt law (packet v a d) d a.holds=some r := by
  cases k : ground v a d with
  | none => simp [inquire,k]
  | some b => cases b <;> simp [inquire,k,bind,Option.bind]

theorem noGround (v law a d) :
    inquire v law a d=some .outside ↔ ground v a d=some false := by
  cases k : ground v a d with
  | none => simp [inquire,k]
  | some b => cases b <;> simp [inquire,k,bind,Option.bind]

theorem cannotMix (v : OnDate) (a : Company) (d : Demand) (h : ground v a d=some true)
    (e : Entry) (m : fits a.charter d.time e=true) : sameDebt a e=false := by
  have k := ((applies ..).mp h).2.1.2.2.2.1
  obtain ⟨r,f,_⟩ := (Capital.proper ..).mp m
  simp [sameDebt,r,f]
  exact fun i j => k.elim (fun x => x i.symm) (fun x => x j.symm)

theorem fixedGround (a : Company) (d : Demand)
    (m : ground .whenAsked a d=some true) :
    ground .atBirth a d=some true := by
  obtain ⟨h,v,c,p,n⟩ := (applies ..).mp m
  simp only [coherent,Bool.and_eq_true] at h
  have b := h.1.1.1.1.1.2
  have t : a.facts.birth.through d.time=true := by
    have u := h.1.1.1.1.2
    have w := h.1.1.1.2
    simp only [Moment.through_iff,Moment.before_iff] at u w ⊢
    omega
  obtain ⟨k,l,f,g,i,j,s,x,_,r⟩ := v
  refine (applies ..).mpr ⟨?_,⟨k,l,f,g,i,j,s,x,b,r⟩,c,p,
    Nat.lt_of_le_of_lt (Capital.later _ _ _ _ t) n⟩
  simpa only [coherent,Bool.and_eq_true] using h

theorem permission (v law a d e)
    (o : inquire v law a d=some (.inside (.assessed e))) (k : e.allows true=true) :
    d.what.amount≤a.history.request.what.amount ∧
    d.what.amount+(Prefix.opening (packet v a d)).credited ≤ a.facts.principal.b.units := by
  let y := packet v a d
  have h := ((decided ..).mp o).2
  have u : d.what.amount≤a.history.request.what.amount := (Prefix.claimBounds _ _ _ _ _ h k).2.1
  have j : a.history.request.what.amount≤(Prefix.opening y).openAmount :=
    ((Prefix.current ..).mp h).2.2.1
  obtain ⟨_,_,m,_⟩ := (Prefix.opening_iff y (Prefix.opening y)).mp rfl
  change (Prefix.opening y).credited+(Prefix.opening y).openAmount=a.facts.principal.b.units at m
  refine ⟨u,?_⟩
  change d.what.amount+(Prefix.opening y).credited≤_
  omega

end Dogma.Secondary.Means.Instant.Presentation.Members
