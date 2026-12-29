import Dogma.FailedDebtorTests



set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction
open Passive

structure Entry where
  b : Debt
  payer : Person
  t : Moment
  steps : List Step
  expense : Evidence
  terms : Terms
  deriving Repr, DecidableEq

def readyAt (f : Entry) :=
  let b := f.b
  Trace.ordered f.steps && single b (process b (start b)
    (Trace.snapshot f.steps b.file.deal f.t)) f.payer &&
    f.expense==.yes && effective b.file f.payer f.t f.terms==some .ordinary

def Basis (f : Entry) :=
  let b := f.b
  let es := Trace.snapshot f.steps b.file.deal f.t
  Trace.Admissible f.steps ∧ Ready b ∧ f.payer∈b.file.group.payers.ids ∧
    b.file.face≤received b es ∧
    sum (others f.payer (process b (start b) es).credits)=0 ∧ f.expense=.yes ∧
    effective b.file f.payer f.t f.terms=some .ordinary

theorem usable (f) : readyAt f=true ↔ Basis f := by
  simp [readyAt,Trace.ordered_iff,single_iff,Basis,and_assoc]

def ids (f : Entry) := f.b.file.group.payers.ids
def share (f : Entry) := Ratio.mk f.b.file.face (ids f).length
def othersDue (f : Entry) := (ids f).filter (fun p => p != f.payer)
def totalBack (f : Entry) :=
  Ratio.mk (f.b.file.face*(othersDue f).length) (ids f).length

def initial (f : Entry) (p : Person) :=
  if readyAt f && decide (p ∈ othersDue f) then some (share f) else none

theorem othersOnly (f p q) : initial f p=some q ↔
    Basis f ∧ p∈ids f ∧ p≠f.payer ∧ q.total=f.b.file.face ∧ q.count=(ids f).length := by
  have a : (readyAt f && decide (p∈othersDue f)) = true ↔
      Basis f ∧ p∈ids f ∧ p≠f.payer := by
    simp [othersDue,usable,List.mem_filter]
  unfold initial
  split
  · rename_i h
    obtain ⟨b,m,n⟩ := a.mp h
    cases q
    simp [share,b,m,n,eq_comm]
  · rename_i h
    simp only [a] at h
    constructor
    · intro z; contradiction
    exact fun ⟨b,m,n,_⟩ => h ⟨b,m,n⟩

theorem own (f : Entry) (h : Basis f) :
    defaultPart f.b.file .payers f.payer=some (share f) ∧ initial f f.payer=none := by
  obtain ⟨_,ok,p,_⟩ := h
  exact ⟨(Plural.default_iff ..).mpr ⟨ok.1,p,rfl,rfl⟩,by simp [initial,othersDue,List.mem_filter]⟩

theorem number (f : Entry) (h : Basis f) :
    (othersDue f).length+1=(ids f).length := by
  obtain ⟨_,ok,p,_⟩ := h
  have eq := (computed (ids f) 1).1
  have d : Many.Distinct ((equalTable (ids f) 1).map Prod.fst) := by rw [eq];exact ok.1.1
  have k := count _ f.payer d (by rw [eq];exact p)
  have size (xs : Table) :
      (others f.payer xs).length=((xs.map Prod.fst).filter (fun j => j != f.payer)).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold others at *
      cases w : x.1 != f.payer <;> simp [List.filter,w,ih]
  rw [size,eq] at k
  simpa [othersDue,equalTable] using k

theorem total (f : Entry) (h : Basis f) :
    0<(share f).count ∧ (share f).count=(totalBack f).count ∧
      (share f).total+(totalBack f).total=f.b.file.face*(share f).count := by
  have i := number f h
  simp only [share,totalBack]
  rw [←i,Nat.mul_succ]
  exact ⟨Nat.zero_lt_succ _,trivial,Nat.add_comm _ _⟩

def integerTable (f : Entry) :=
  calculate f.b f.payer f.t f.steps f.expense f.terms

theorem old (f : Entry) (h : Basis f) (xs : Table) :
    integerTable f=some (.costs xs) ↔
    ∃ n,(share f).integer=some n ∧ xs=others f.payer (equalTable (ids f) n) := by
  obtain ⟨ord,r,m,p,w,e,d⟩ := h
  have l : 0<(ids f).length := Nat.zero_lt_succ _
  have sc : consequence f.b.file f.payer f.t f.terms = some (.costs xs) ↔
      bill f.b.file f.payer none = some xs := by
    unfold consequence
    rw [d]
    change (bill _ _ none).map Result.costs = _ ↔ _
    cases bill f.b.file f.payer none <;> simp
  simp only [integerTable,calculate_iff,ord,r,m,p,w,e,true_and,sc,bill_iff]
  simp only [share,integer_iff,l,true_and]
  constructor
  · rintro ⟨ys,⟨_,eq⟩,rfl⟩
    rcases eq with g|⟨_,n,y,rfl⟩
    · contradiction
    exact ⟨n,y,rfl⟩
  · rintro ⟨n,y,rfl⟩
    have g := computed (ids f) n
    exact ⟨_,⟨⟨r.1,g.1,g.2.trans y⟩,.inr ⟨rfl,n,y,rfl⟩⟩,rfl⟩
end Dogma.Plural.ShareBack.Fraction
