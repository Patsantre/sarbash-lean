import Dogma.RenewalVersion



set_option autoImplicit false
namespace Dogma.Renewal.Supplement.Version
open Security Security.Statement

structure File where
  history : History
  prior : Fields
  instrument : Instrument
  agreed : Bool
  consents : List (Assent × Change)

def valid (x : File) (f : Annex) :=
  let r := x.instrument.relation
  matched x.history f.main && x.prior==f.record.first &&
    r.main==f.main.first.b && Backing.attaches r &&
    r.method != .independentGuarantee && f.main.first.b.debtor != r.provider

def signed (x : File) (f : Annex) (p : Assent × Change) :=
  p.2==f.record && supported x.history p.1 && agreesTo f.main x.instrument p.1



def report (v : Reading) (f : Annex) (t : Moment) (x : File) :=
  if valid x f && f.main.effective.through t then
    let a := result v f t .noOther
    some (commands f a,if a != Effect.substituted then Outcome.unchanged
      else if x.agreed && x.consents.any (signed x f) then .linked else .released)
  else none

theorem signed_iff (x f p) :
    signed x f p=true ↔ p.2=f.record ∧ (p.1.anyRemainder=true → p.1.original=x.history.original) ∧
      Assents f.main x.instrument p.1 := by
  cases k : p.1.anyRemainder <;>
    simp [signed,supported,agreesTo,Assents,k,and_assoc]

theorem linked_iff (v f t x l) :
    report v f t x=some (l,.linked) ↔ valid x f=true ∧ f.main.effective.through t=true ∧ applyTo v f t=true ∧
      l=[replacement f] ∧ x.agreed=true ∧ ∃ p ∈ x.consents, p.2=f.record ∧
      (p.1.anyRemainder=true → p.1.original=x.history.original) ∧ Assents f.main x.instrument p.1 := by
  cases c : valid x f <;> cases y : f.main.effective.through t <;> cases e : applyTo v f t <;>
    simp [report,result,c,y,e,commands,List.any_eq_true,signed_iff,and_assoc,eq_comm (a:=l)]

theorem complete (v f t x l) (h : report v f t x=some (l,.linked)) :
    SameAct f t ∧ x.prior=f.record.first ∧
    f.main.first.b.units+amount x.history f.main=x.history.original.b.units ∧
    0<f.main.first.b.units ∧ original f ∉ l ∧
    ∃ p ∈ x.consents, p.2=f.debtor ∧ p.2=f.creditor ∧ p.1.replacement=f.main.second := by
  obtain ⟨k,_,w,rfl,_,p,a,b,_,c⟩ := (linked_iff ..).mp h
  simp only [valid,Bool.and_eq_true,beq_iff_eq,and_assoc] at k
  obtain ⟨n,m,_⟩ := remainder _ _ k.1
  have r := (selected v f t .noOther).1.mpr w
  obtain ⟨s,_,y,z⟩ := exact _ _ _ _ r
  rw [y] at z
  simp only [Assents] at c
  obtain ⟨_,_,_,_,_,_,_,_,g,_⟩ := c
  exact ⟨s,k.2.1,m,n,z,p,a,b.trans s.1.symm,b.trans s.2.1.symm,g⟩
end Dogma.Renewal.Supplement.Version
