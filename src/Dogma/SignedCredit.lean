import Dogma.SeparatePleas


set_option autoImplicit false
namespace Dogma.Plural.Formation.Register
open Parties Defence.Personal

deriving instance DecidableEq, Repr for Base

structure Text where
  version : Key
  contents : Base
  partners : Side
  banks : Side
  deriving Repr, DecidableEq

def edition (b : Base) (k : Credit) : Text := ⟨k.version,b,k.partners,k.banks⟩
def select (xs : List Text) (v : Key) := xs.filter fun a => a.version==v

def closed (xs : List Text) (b : Base) (k : Credit) :=
  if select xs k.version=[edition b k] then credit b k else none

theorem contract_iff (xs b k f) : closed xs b k=some f ↔
    select xs k.version=[edition b k] ∧ credit b k=some f := by
  unfold closed
  split <;> simp_all

theorem oneText {xs b k f z a g} (h : closed xs b k=some f) (t : closed xs z a=some g)
    (same : k.version=a.version) :
    b=z ∧ k.partners=a.partners ∧ k.banks=a.banks ∧ f=g := by
  obtain ⟨l,c⟩ := (contract_iff ..).mp h
  obtain ⟨r,d⟩ := (contract_iff ..).mp t
  rw [same] at l
  have u := l.symm.trans r
  simp [edition,same] at u
  obtain ⟨rfl,p,q⟩ := u
  have first := (voluntary ..).mp c
  have second := (voluntary ..).mp d
  obtain ⟨_,_,_,_,_,rfl⟩ := first
  obtain ⟨_,_,_,_,_,rfl⟩ := second
  exact ⟨rfl,p,q,by simp [planned,p,q,same]⟩

def hearing (xs : List Text) (b : Base) (k : Credit) (c : Case) (d : Person) :=
  if closed xs b k=some c.file then Defence.Personal.inspect c d else none

theorem hearing_iff (xs b k c d y) : hearing xs b k c d=some y ↔
    select xs k.version=[edition b k] ∧ credit b k=some c.file ∧
    Defence.Personal.inspect c d=some y := by
  unfold hearing
  rw [←and_assoc,←contract_iff]
  split <;> simp_all



theorem other_statement {xs b k} {c : Case} {d} {p q : List (Item Statement)} {x : Item Statement} {a y}
    (h : hearing xs b k {c with filings:=p++x::q} d=some a)
    (t : hearing xs b k {c with filings:=p++q} d=some y)
    (notMine : x.what.who≠d) : a=y := by
  have l := ((hearing_iff ..).mp h).2.2
  have r := ((hearing_iff ..).mp t).2.2
  unfold Defence.Personal.inspect at l r
  split at l <;> try contradiction
  split at r <;> try contradiction
  rw [←Option.some.inj l,←Option.some.inj r]
  rename_i ready1 ready2
  have no (u : Item Basis) (m : Bool) :
      validStatement {c with filings:=p++x::q} d u m =
      validStatement {c with filings:=p++q} d u m := by
    have drop : (heard {c with filings:=p++x::q}).any (fun v =>
        filed c d u v && (!m || entered c v)) =
        (heard {c with filings:=p++q}).any (fun v =>
          filed c d u v && (!m || entered c v)) := by
      clear h t l r ready1 ready2
      simp only [heard]
      induction p with
      | nil =>
        have bad : filed c d u x=false := by simp [filed,notMine]
        cases time : x.time.through c.cut <;> simp [bad,time]
      | cons z ps ih =>
        cases zz : z.time.through c.cut <;> simp [zz,ih]
    exact congrArg (fun e => onlyBar u && e) drop
  have f (m : Bool) :
      (fun u => validStatement {c with filings:=p++x::q} d u m) =
      (fun u => validStatement {c with filings:=p++q} d u m) :=
    funext fun u => no u m
  unfold standing
  rw [f true,f false]
  rfl
end Dogma.Plural.Formation.Register
