import Dogma.ContractRank
import Dogma.ContractCost
import Dogma.SecurityIdentity



set_option autoImplicit false
namespace Dogma.Third.Contractual
open Priority Priority.ContractRank Costs

structure Dossier where
  primary : Item Extension
  papers : List (Item Security)
  cut : Moment
  deriving Repr

def established (d : Dossier) (b : Bond) :=
  (signedOnce d.primary d.papers d.cut).any fun bs => decide (b ∈ bs)

def Agreed (d : Dossier) (b : Bond) :=
  Many.Distinct (d.papers.map Item.deal) ∧ Trace.Admissible d.papers ∧
  ∃ g ∈ d.papers, g.time.through d.cut=true ∧ Undertook d.primary g b

theorem source (d b) : established d b=true ↔ Agreed d b := by
  unfold established Agreed
  rw [← signed_iff]
  cases signedOnce d.primary d.papers d.cut <;> simp [Option.any]

theorem dependent (d b) (h : Agreed d b) :
    b.basis=.accessory ∧ b.debtor≠b.creditor ∧ 0<b.units := by
  obtain ⟨_,_,g,_,_,n,_,_,_,_,_,_,_,_,_,l,rfl⟩ := h
  simp only [wellNamed,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at n
  exact ⟨rfl,Ne.symm n.1.1.1.2,by change 0 < min d.primary.what.amount g.what.limit; omega⟩


def term (d : Dossier) (b : Bond) (q : Layers) :=
  if established d b then
    some (generalFor .named (ranked .named q) q.question.needed q.question.clashWithNature)
  else none

theorem rule314 (d b q) : term d b q = some general ↔
    Agreed d b ∧ q.question.needed=true ∧ q.question.specific=.missing ∧
      q.question.otherLaw=.missing ∧ q.contract=.missing := by
  simp [term,source,general,application_iff,subject,hierarchy,at_head,ranked,table,
    standard,layer,special_free,forbid,and_assoc]

structure Text where
  deal : Deal
  number : Key
  clause : Evidence
  deriving DecidableEq, Repr

inductive Allocation where
  | unestablished | otherDocument | outside | conflict
  | answers (xs : List (Person × Nat))
  deriving DecidableEq, Repr

def cost (d : Dossier) (b : Bond) (x : Text) (f : Freight) (law : Bool) (force : Evidence) :=
  if !established d b then Allocation.unestablished
  else if x.deal≠b.deal ∨ x.number≠b.key then .otherDocument
  else if f.destination ∉ f.undertaking then .outside
  else if x.clause=.conflict ∨ force=.conflict then .conflict
  else .answers (candidates b f law x.clause force)

theorem assigned (d b x f law force p n) :
    (∃ xs, cost d b x f law force = .answers xs ∧ (p,n) ∈ xs) ↔
    Agreed d b ∧ x.deal=b.deal ∧ x.number=b.key ∧ partOf f ∧
    ∃ c m, x.clause.allows c=true ∧ force.allows m=true ∧ n=f.expense ∧
      p = (if c ∧ ¬(law ∧ m) then b.creditor else b.debtor) := by
  by_cases a : established d b=true
  · rw [← source,a]
    by_cases j : x.deal=b.deal
    · by_cases k : x.number=b.key
      · by_cases u : f.destination ∈ f.undertaking
        · by_cases e : x.clause = .conflict
          · simp [cost,a,j,k,u,e,Evidence.allows]
          by_cases m : force = .conflict
          · simp [cost,a,j,k,u,m,Evidence.allows]
          simp [cost,a,j,k,u,e,m,candidates_iff,partOf]
        simp [cost,a,j,k,u,partOf]
      simp [cost,a,j,k]
    simp [cost,a,j]
  simp [cost,a,← source]

def papers : Dossier := ⟨postponement,[consent],⟨2,1⟩⟩
def surety : Bond := ⟨2,8,2,.accessory,30,20,.doAct,.money 1,60⟩
def noneFound : Layers := ⟨ContractRank.gap,.missing,.missing⟩


def bank : Freight := ⟨7,some 7,7,[7],2⟩

theorem examples :
    term papers surety noneFound = some general ∧
    term papers surety {noneFound with contract:=found} =
      some (.consider (.reached .contract found)) ∧
    term {papers with cut:=⟨2,0⟩} surety noneFound=none ∧
    term {papers with papers:=[]} surety noneFound=none ∧
    term papers {surety with units:=70} noneFound=none ∧
    term papers tort noneFound=none ∧
    cost papers surety ⟨8,2,.unknown⟩ (bank) false .no = .answers [(30,2),(20,2)] ∧
    cost papers surety ⟨8,2,.yes⟩ (bank) true .yes = .answers [(30,2)] ∧
    cost papers surety ⟨8,2,.yes⟩ (bank) false .no = .answers [(20,2)] ∧
    cost papers surety ⟨8,2,.conflict⟩ (bank) false .no = .conflict ∧
    cost papers surety ⟨8,2,.yes⟩ {bank with undertaking:=[]} false .no = .outside ∧
    cost papers surety ⟨7,2,.yes⟩ (bank) false .no = .otherDocument ∧
    cost papers tort ⟨8,2,.yes⟩ (bank) false .no = .unestablished := by decide
end Dogma.Third.Contractual
