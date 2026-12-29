import Dogma.CompanyPaper
set_option autoImplicit false
namespace Dogma.Verification.Company



def proposed (p : Presentation) := {p.bond with creditor:=p.person}
def matchesPayment (g : Grant) (p : Presentation) (x : Item Delivery) (t : Moment) :=
  ordinary g p && p.person==p.named && g.document != x.uid && (proposed p).direct x &&
  x.time.inside p.time t

def Matched (g : Grant) (p : Presentation) (x : Item Delivery) (t : Moment) :=
  Scope g p ∧ p.person=p.named ∧ g.document≠x.uid ∧ Qualifies (proposed p) x ∧
    p.time.through x.time=true ∧ x.time.through t=true

theorem matches_iff (g p x t) :
    matchesPayment g p x t=true ↔ Matched g p x t := by
  simp [matchesPayment,Matched,ordinary_iff,direct_iff,Moment.inside,and_assoc]

def file (p : Presentation) (authority : Bool) : Recipient.File :=
  let m := if authority then Recipient.Capacity.valid else .none
  ⟨p.bond,[⟨p.named,p.bond.creditor,p.bond.key,p.bond.deal,m⟩],[],p.identified⟩

theorem path (g p x t sig) (m : Matched g p x t) :
    let u := active g p x.time sig
    Recipient.routed .author (file p u) x [] t=
      some (settle p.bond.units (if u then x.what.units else 0)) := by
  obtain ⟨s,q,_,d,_,atCut⟩ := m
  have recd : x.what.recipient=p.person := d.2.2.1.2.1.symm
  have other : p.named≠p.bond.creditor := s.2.2.2.2.2.2.2.1
  have pos : (proposed p).direct x=true := (direct_iff ..).mpr d
  unfold proposed at pos
  dsimp only
  cases active g p x.time sig <;>
    simp [file,Recipient.routed,Recipient.atSource,Recipient.towards,Recipient.empowered,
      Recipient.Capacity.onDate,Recipient.protectedBy,Recipient.flow,Trace.ordered,atCut,
      recd,pos,q,other,Ne.symm other] at * <;> exact pos

structure Row where
  signature : Bool
  authority : Bool
  result : Account
  deriving Repr, DecidableEq

def row (g : Grant) (p : Presentation) (x : Item Delivery) (sig : Bool) : Row :=
  let u := active g p x.time sig
  ⟨sig,u,settle p.bond.units (if u then x.what.units else 0)⟩

def answers (g : Grant) (p : Presentation) (x : Item Delivery) (t : Moment) :=
  if matchesPayment g p x t then p.authenticSignature.options.map (row g p x) else []

theorem allRows (g p x t z) :
    z ∈ answers g p x t ↔ Matched g p x t ∧
      p.authenticSignature.allows z.signature=true ∧
      z.authority=active g p x.time z.signature ∧
      Recipient.Accounted .author (file p z.authority) x [] t z.result := by
  unfold answers
  by_cases m : Matched g p x t
  · have ok := (matches_iff ..).mpr m
    simp only [ok,if_true,List.mem_map,Evidence.option_iff,←Recipient.routed_iff]
    constructor
    · rintro ⟨sig,k,rfl⟩
      exact ⟨m,k,rfl,path _ _ _ _ sig m⟩
    · rcases z with ⟨sig,u,a⟩
      rintro ⟨_,k,e,h⟩
      dsimp only at e h k
      subst u
      rw [path _ _ _ _ sig m] at h
      exact ⟨sig,k,by rw [←Option.some.inj h]; rfl⟩
  · simp [matches_iff,m]

theorem possible (g p x t) (m : Matched g p x t) :
    answers g p x t≠[] ↔ p.authenticSignature≠.conflict := by
  simp only [answers,(matches_iff ..).mpr m,if_true]
  cases p.authenticSignature <;> simp [Evidence.options,Evidence.allows,List.filter]

theorem balances (g p x t z) (m : z∈answers g p x t) :
    z.result.credited+z.result.openAmount=p.bond.units ∧
    z.result.credited+z.result.extra=(if z.authority then x.what.units else 0) := by
  simp only [answers] at m
  split at m
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    simp [row,settle]; omega
  contradiction

end Dogma.Verification.Company
