import Dogma.SaleText
import Dogma.ReturnSale
set_option autoImplicit false
namespace Dogma.Sale.Signed



def separateParty (d : EndFile) (x : Item ActionOnAsset) :=
  if burden d.sale.terms x && x.time.through d.cutoff && beforeHandback d x.time
  then x.what.counterparty != d.sale.terms.buyer && x.what.counterparty != d.sale.terms.seller
  else true

inductive Stage where
  | prior (origin : Report)
  | ended (origin : Report) (state : Exit) (regard : Bool)
  deriving Repr, DecidableEq

def required (d : EndFile) (r : Faith.Reading) :=
  Faith.duty ⟨d.sale.terms.deal,d.sale.terms.seller,d.sale.terms.buyer,.obligation⟩
    r .windingUp d.sale.terms.buyer d.sale.terms.seller .regard

def examine (xs : List Draft) (d : EndFile) (r : Faith.Reading) : Option Stage :=
  if d.termination.time.through d.cutoff then
    if d.acts.all (separateParty d) then do
      let a ← read xs d.sale
      let y ← assess d
      return Stage.ended a y (required d r)
    else none
  else (read xs {d.sale with atTime:=d.cutoff}).map Stage.prior

theorem prior_iff (xs d r a) :
    examine xs d r=some (.prior a) ↔
      d.termination.time.through d.cutoff=false ∧
        read xs {d.sale with atTime:=d.cutoff}=some a := by
  cases k : d.termination.time.through d.cutoff <;>
    cases z : d.acts.all (separateParty d) <;>
    cases p : read xs d.sale <;> cases e : assess d <;>
      simp [examine,k,z,p,e,bind,Option.bind,pure]

theorem ended_iff (xs d r a y b) :
    examine xs d r=some (.ended a y b) ↔
      d.termination.time.through d.cutoff=true ∧
      (∀ w ∈ d.acts, separateParty d w=true) ∧ read xs d.sale=some a ∧
      assess d=some y ∧ required d r=b := by
  rw [←List.all_eq_true]
  cases k : d.termination.time.through d.cutoff <;>
    cases z : d.acts.all (separateParty d) <;>
    cases p : read xs d.sale <;> cases e : assess d <;>
      simp [examine,k,z,p,e,bind,Option.bind,pure]

theorem inForce {xs d r a y} (h : examine xs d r=some (.ended a y true)) :
    d.termination.time.through d.cutoff=true ∧ Faith.Covered r.stages .windingUp ∧
    Result d.sale a ∧ assess d=some y := by
  obtain ⟨t,_,m,p,g⟩ := (ended_iff ..).mp h
  have stage := (Faith.duty_iff ..).mp g
  simp at stage
  exact ⟨t,stage.2,((read_iff ..).mp m).2,p⟩

theorem third {xs d r a y b} (h : examine xs d r=some (.ended a y b)) :
    y.badPledge=true ↔ ∃ w ∈ d.acts,
      burden d.sale.terms w=true ∧ w.time.through d.cutoff=true ∧ beforeHandback d w.time=true ∧
      w.what.counterparty≠d.sale.terms.buyer ∧ w.what.counterparty≠d.sale.terms.seller := by
  obtain ⟨_,g,_,p,_⟩ := (ended_iff ..).mp h
  have same : y.badPledge=adverse d := by
    unfold assess at p
    cases u : run d.sale <;> simp [u,bind,Option.bind] at p
    split at p <;> try contradiction
    split at p <;> cases p <;> rfl
  rw [same,adverse,List.any_eq_true]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨x,m,⟨l,n⟩,f⟩
    have e := g _ m
    simp only [separateParty,l,n,f,Bool.and_self,if_true,Bool.and_eq_true,bne_iff_ne] at e
    exact ⟨x,m,l,n,f,e⟩
  rintro ⟨x,m,l,n,f,_⟩
  exact ⟨x,m,⟨l,n⟩,f⟩

def trial (k time : Nat) :=
  {exampleEnd [{pledge 5 with what:={ (pledge 5).what with counterparty:=k}},hand 6]
    with cutoff:=⟨3,time⟩}
def paidSale : Report := ⟨⟨1,0,0⟩,⟨5,0,0⟩,20,5⟩
def requested := some (obligation (trial 30 1))
theorem starts :
    examine book (trial 30 0) Faith.writer=some (.prior paidSale) ∧
    examine book (trial 30 1) Faith.writer=some (.ended paidSale ⟨20,requested,false⟩ true) ∧
    examine book (trial 30 5) Faith.writer=some (.ended paidSale ⟨20,requested,true⟩ true) ∧
    examine book (trial 30 6) Faith.writer=some (.ended paidSale ⟨10,none,true⟩ true) ∧
    examine book (trial 30 6) Faith.narrower=some (.ended paidSale ⟨10,none,true⟩ false) ∧
    examine book (trial 20 4) Faith.writer=some (.ended paidSale ⟨20,requested,false⟩ true) ∧
    examine book (trial 20 5) Faith.writer=none ∧ examine book (trial 10 5) Faith.writer=none ∧
    examine [⟨1,seven⟩] (trial 30 6) Faith.writer=none ∧
    examine book {trial 30 6 with acts:=[hand 5,pledge 6]} Faith.writer=
      some (.ended paidSale ⟨10,none,false⟩ true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Sale.Signed
