import Dogma.PledgeCompany
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Company
open Obligations.StatutoryDebt
open Denial

def One (i : Input) (x : Record) (t : Moment) (p : Person) :=
  let old := i.file.payment.primary.b.debtor
  (p≠old ∧ caseAt i x t=.ok ⟨.passed,[⟨p,.unlimited⟩],some (clock x.occurred)⟩) ∨
  (p=old ∧ caseAt i x t=.ok ⟨.sameEntity,[⟨p,.unlimited⟩],none⟩)

theorem exactParty (i x t p) :
    select i x t=some p ↔ One i x t p := by
  unfold select One
  cases h : caseAt i x t with
  | error => simp [Except.toOption]
  | ok o =>
    obtain ⟨k,hs,e⟩ := o
    cases hs with
    | nil => cases k <;> simp [Except.toOption,located]
    | cons a rest =>
      cases rest with
      | cons => cases k <;> simp [Except.toOption,located]
      | nil =>
        obtain ⟨u,d⟩ := a
        cases k <;> cases d <;> cases e <;> simp [Except.toOption,located]
        · exact ⟨fun ⟨⟨d,n⟩,e⟩ => ⟨e ▸ n,e,d⟩,fun ⟨n,e,d⟩ => ⟨⟨d,e.symm ▸ n⟩,e⟩⟩
        · intro eq;subst u;rfl

def atChange (x : Record) (p : Person) : Party := ⟨p,x.occurred,x.occurred⟩
def scope (i : Input) (x : Record) :=
  let b := i.file.payment.primary.b
  x.ordinary=true ∧ b.conduct=.doAct ∧ b.object=.money i.data.currency ∧ 0<b.units
instance (i x) : Decidable (scope i x) := by unfold scope;infer_instance

def examine (i : Input) (x : Record) (v : Timing) (s : Size) (t : Moment) : Option Status := do
  if scope i x then
    let p ← select i x t
    if allowed i (atChange x p) t then
      some (assessment i (atChange x p) i.file.payment.primary.b.units v s t)
    else none
  else none

theorem company_iff (i x v s t z) :
    examine i x v s t=some z ↔ scope i x ∧ ∃ p, One i x t p ∧ Ready i (atChange x p) t ∧
       z=assessment i (atChange x p) i.file.payment.primary.b.units v s t := by
  simp only [examine,←exactParty,←allowed_iff]
  split
  · rename_i h
    cases select i x t with
    | none => simp [h]
    | some p =>
      cases r : allowed i (atChange x p) t <;> simp [h,r,bind,Option.bind] <;> exact eq_comm
  rename_i h; simp [h]

theorem continuous (i x v s t z) (ok : examine i x v s t=some z) :
    One i x t z.title.debtor ∧
    z.title={i.file.payment.primary.b with debtor:=z.title.debtor} ∧
    z.collectible=z.title.units ∧ z.beforeRefusal=Inheritance.own i.file i.data t ∧
    z.why=refusedAt i (atChange x z.title.debtor) v s t := by
  obtain ⟨_,p,a,⟨_,k,l,_⟩,rfl⟩ := (company_iff ..).mp ok
  exact ⟨a,rfl,rfl,(survives _ _ t k l).2,rfl⟩

theorem speaker (i x v s t z r) (ok : examine i x v s t=some z) (h : z.why=some r) :
    ∃ o, i.offer=some o ∧ (o.request.offered.what.giver=z.title.debtor ∨
      o.request.offered.what.giver=i.file.payment.i.surety) := by
  obtain ⟨_,p,_,_,rfl⟩ := (company_iff ..).mp ok
  exact properParty i (atChange x p) v s t r h
end Dogma.Personal.Transfer.Collateral.Damage.Current.Company
