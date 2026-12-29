import Dogma.ForfeitSource
import Dogma.EventKeys




set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Frequency
open Source (key Basis ruleAt)
open Obligations.Penalty (Selected)
structure Clause where
  id : Key
  page : Page
  basis : Basis
  named : Trigger
  rate : Selected




def mentions (p : Page) (b : Basis) (g : Trigger) :=
  match b with
  | .law => p.papers.law.any (fun (s : Statute) => s.cause==g)
  | .agreement => p.papers.draft.any fun (o : Writing.Offer) =>
      decide ((key p,g) ∈ o.subject) &&
        o.subject.all (fun r => decide (r.1=key p → r.2=g))
def about (p : Page) (b : Basis) (g : Trigger) :=
  match b with
  | .law => ∃ s, p.papers.law=some s ∧ s.cause=g
  | .agreement => ∃ o, p.papers.draft=some o ∧ (key p,g) ∈ o.subject ∧
      ∀ r ∈ o.subject, r.1=key p → r.2=g
theorem named (p b g) : mentions p b g=true ↔ about p b g := by
  cases b with
  | law => cases h : p.papers.law <;> simp [mentions,about,h,Option.any]
  | agreement =>
    cases h : p.papers.draft <;> simp [mentions,about,h,Option.any,List.all_eq_true]
    intro _
    constructor
    · intro f r i eq
      exact (f r i).resolve_left (fun u => u eq)
    · intro f r i
      by_cases t : r.1=key p
      · exact .inr (f r i t)
      exact .inl t

def qualified (x : Clause) :=
  mentions x.page x.basis x.named &&
    decide (ruleAt x.page x.named x.basis=.chosen x.rate)
def proper (x : Clause) :=
  about x.page x.basis x.named ∧ ruleAt x.page x.named x.basis=.chosen x.rate
theorem clause (x) : qualified x=true ↔ proper x := by simp [qualified,proper,named]

theorem applies (x e) (ok : proper x) :
    ruleAt x.page e x.basis=.chosen x.rate ↔ within x.named e=true := by
  rcases x with ⟨i,p,b,g,r⟩
  cases b with
  | law =>
    obtain ⟨⟨s,h,f⟩,k⟩ := ok
    obtain ⟨z,t,v,_,y⟩ := (Source.minimum ..).mp k
    change p.papers.law=some z at t
    change p.papers.law=some s at h
    rw [h] at t
    cases t
    rw [Source.minimum]
    change r=⟨.statute,s.minimum⟩ at y
    simp [h,v,f,y]
  | agreement =>
    obtain ⟨⟨o,h,has,all⟩,k⟩ := ok
    obtain ⟨z,t,u,w,d,a,b,_,l,m,q⟩ := (Source.direct ..).mp k
    change p.papers.draft=some z at t
    change p.papers.draft=some o at h
    rw [h] at t
    cases t
    rw [Source.direct]
    constructor
    · rintro ⟨z,t,_,_,_,_,_,⟨r,rh,eq,c⟩,_⟩
      change p.papers.draft=some z at t
      rw [h] at t
      cases t
      exact (all _ rh eq) ▸ c
    · intro w'
      exact ⟨o,h,u,w,d,a,b,⟨_,has,rfl,w'⟩,l,m,q⟩

theorem kind (x late breach e) (q : proper x) (b : observed late breach=some e) :
    ruleAt x.page e x.basis=.chosen x.rate ↔ Kind x.named breach late :=
  (applies x e q).trans (within_iff _ _ _ _ b)
end Dogma.Forfeit.Law.File.Frequency
