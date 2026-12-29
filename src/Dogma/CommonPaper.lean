import Dogma.CommonFrame
import Dogma.UnityPaper



set_option autoImplicit false
namespace Dogma.CommonFrame.Paper
open Unity.Paper

def pair (b : Bond) : Relation :=
  ⟨⟨⟨⟨b.debtor,[]⟩,⟨b.creditor,[]⟩,.another⟩,b.key,b.deal,b.source,
    b.basis,b.object,b.units⟩,b.conduct⟩

theorem ordinary (b : Bond) (x : Demand) : describes (pair b) x=true ↔
    b.debtor≠b.creditor ∧ 0<b.units ∧ b.answer=x := by
  cases x
  simp [describes_iff,Describes,Plural.Frame,pair,Bond.answer,Parties.Side.ids,
    ← Many.distinct_iff,Many.distinct,and_assoc]
  intro _ _
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨b.symm,a.symm,c.symm,d.symm,e.symm⟩,
         fun ⟨a,b,c,d,e⟩ => ⟨b.symm,a.symm,c.symm,d.symm,e.symm⟩⟩

inductive Phase where | ended | retained | separate
  deriving DecidableEq, Repr

def phase (p : Position) : Phase :=
  if !p.survives then .ended
  else if p.guarantor==p.bond.creditor then .retained else .separate

def roles (p : Position) (x : Demand) := p.survives && (supports p).matches x

theorem roles_iff (p x) : roles p x=true ↔
    p.survives=true ∧ x.byWhom=p.bond.creditor ∧ x.against=p.guarantor ∧
      x.conduct=p.bond.conduct ∧ x.object=p.bond.object ∧ x.quantity=p.bond.units := by
  simp [roles,supports,Bond.matches,and_assoc]
  intro _
  exact ⟨fun ⟨b,c,d,e,g⟩ => ⟨b.symm,c.symm,d.symm,e.symm,g.symm⟩,
         fun ⟨b,c,d,e,g⟩ => ⟨b.symm,c.symm,d.symm,e.symm,g.symm⟩⟩

theorem retained (p) : phase p=.retained ↔ p.survives=true ∧
    p.guarantor=p.bond.creditor := by
  cases a : p.survives <;> simp [phase,a] <;> split <;> simp_all

theorem separate (p) : phase p=.separate ↔ distinctDemand p=true := by
  cases a : p.survives <;> simp [phase,a,distinctDemand] <;> split <;> simp_all

theorem ends (p) : phase p=.ended ↔ p.survives=false := by
  cases a : p.survives <;> simp [phase,a] <;> split <;> simp

theorem coincident (p : Position) (h : phase p=.retained) :
    (∃ x, roles p x=true) ∧ (¬∃ x, describes (pair (supports p)) x=true) ∧
      distinctDemand p=false := by
  obtain ⟨a,b⟩ := (retained ..).mp h
  exact ⟨⟨(supports p).answer,by simp [roles,exact_request,a]⟩,
    by simp [ordinary,supports,b],by simp [distinctDemand,b]⟩

def intact (p : Position) :=
  p.survives && p.bond.debtor != p.bond.creditor && p.guarantor != p.bond.debtor &&
    p.guarantor != p.bond.creditor && decide (0<p.bond.units)

def Initial (p : Position) :=
  p.survives=true ∧ p.bond.debtor≠p.bond.creditor ∧ p.guarantor≠p.bond.debtor ∧
    p.guarantor≠p.bond.creditor ∧ 0<p.bond.units

theorem intact_iff (p) : intact p=true ↔ Initial p := by
  simp [intact,Initial,and_assoc]

theorem issuer {s p zs q} (a : p.bond.debtor≠p.bond.creditor)
    (k : Path s p zs q) : q.bond.debtor≠q.bond.creditor := by
  induction k with
  | done => exact a
  | step h _ ih => exact ih (Ne.symm h.2.2.2.2.1)

structure Picture where
  main : Bond
  surety : Option Demand
  state : Phase
  deriving Repr, DecidableEq

def showAt (p : Position) : Picture :=
  ⟨p.bond,if p.survives then some (supports p).answer else none,phase p⟩

def read (s : Bool) (p : Position) (t : Moment) (zs : List (Item Order)) :=
  if intact p then (readAt s p t zs).map showAt else none

def Seen (s : Bool) (p : Position) (t : Moment) (zs : List (Item Order)) (q : Position) :=
  Initial p ∧ Trace.Admissible zs ∧ Path s p (zs.filter (fun z => z.time.through t)) q

theorem read_iff (s p t zs v) : read s p t zs=some v ↔
    ∃ q, Seen s p t zs q ∧ showAt q=v := by
  by_cases a : Initial p <;> simp [read,Option.map_eq_some,Seen,public,intact_iff,and_assoc,exists_and_left,a]

theorem main (s p t zs q) (k : Seen s p t zs q) :
    describes (pair q.bond) q.bond.answer=true ∧ q.bond.debtor≠q.guarantor ∧
    q.bond.units=p.bond.units := by
  have a := continuous k.2.2
  have b := issuer k.1.2.1 k.2.2
  exact ⟨(ordinary ..).mpr ⟨b,a.2.1.symm ▸ k.1.2.2.2.2,rfl⟩,
    by rw [a.1,a.2.2.2.1]; exact Ne.symm k.1.2.2.1,a.2.1⟩

theorem alive (s p t zs q) (k : Seen s p t zs q) (x : Demand) :
    (showAt q).surety=some x ↔
    (s=true ∨ ∀ z∈zs, z.time.through t=true → z.what.buyer≠p.guarantor) ∧
    (supports q).answer=x := by
  have a := (continuous k.2.2).2.2.2.2
  simp [showAt,a,k.1.1,List.mem_filter]

theorem described (s p t zs q) (k : Seen s p t zs q) (x : Demand) :
    phase q=.separate ∧ roles q x=true ↔
    q.survives=true ∧ describes (pair (supports q)) x=true := by
  have a : 0<q.bond.units := (main s p t zs q k).2.2.symm ▸ k.1.2.2.2.2
  simp [separate,distinctDemand,roles,exact_request,ordinary,supports,a,and_assoc]
  exact fun k _ _ => k

end Dogma.CommonFrame.Paper
