import Dogma.AlertShare
set_option autoImplicit false
namespace Dogma.Personal.Alert.Demand
open Transfer Exceptions




def attached (f : File) (p : Paper) :=
  p.forClaim && p.available.earlier f.stop &&
    ((p.reason==f.p.callId && f.p.called.earlier f.stop) ||
     f.p.suit.any (fun z => p.reason==z.1 && f.p.called.through z.2 && z.2.earlier f.stop))
def owes (w : Basis) (f : File) (p : Paper) :=
  notice w f.p f.stop f.letters f.joined && decide (p ∈ f.proof) && attached f p

theorem owes_iff (w f p) : owes w f p=true ↔
    notice w f.p f.stop f.letters f.joined=true ∧ p ∈ f.proof ∧
    p.forClaim=true ∧ p.available.earlier f.stop=true ∧
    ((p.reason=f.p.callId ∧ f.p.called.earlier f.stop=true) ∨
     ∃ t, f.p.suit=some (p.reason,t) ∧ f.p.called.through t=true ∧ t.earlier f.stop=true) := by
  cases k : f.p.suit with
  | none => simp [owes,attached,k,Option.any,and_assoc]
  | some z =>
    obtain ⟨n,t⟩ := z
    simp [owes,attached,k,Option.any,and_assoc,eq_comm (a:=n) (b:=p.reason)]

def omitted (w : Basis) (f : File) :=
  f.proof.any (fun p => owes w f p && !(returned f p.available p.id f.sent)) ||
  f.issues.any (fun d => due w f d && !(returned f d.available d.id f.told))

theorem omission (w f) : omitted w f=true ↔
    (∃ p, owes w f p=true ∧ returned f p.available p.id f.sent=false) ∨
    (∃ d, due w f d=true ∧ returned f d.available d.id f.told=false) := by
  simp only [omitted,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  apply or_congr
  · constructor
    · rintro ⟨p,_,e⟩; exact ⟨p,e⟩
    · rintro ⟨p,h,y⟩; exact ⟨p,((owes_iff ..).mp h).2.1,h,y⟩
  · constructor
    · rintro ⟨d,_,e⟩; exact ⟨d,e⟩
    · rintro ⟨d,h,y⟩
      have e := h
      simp [due] at e
      exact ⟨d,e.1.2,h,y⟩

def excludes (w : Basis) (f : File) (d : Defect) :=
  !f.agreement && due w f d && omitted w f



def consider (w : Basis) (f : File) (d : Defect)
    (a : Fund) (b : Volume.Claim) (p : Papers.Parts) (law : Reading) (rules : List Clause)
    (claim : Bond) (t : Moment) :=
  if distinctFile f a && Papers.bound a b p && retains law a.i .title rules==some true then
    (result a t).bind fun z =>
      if matchesDebt (atPayment f) a z claim then some (excludes w (atPayment f) d) else none
  else none

theorem considered (w f d a b p law rules claim t x) :
    consider w f d a b p law rules claim t=some x ↔
      distinctFile f a=true ∧ Papers.bound a b p=true ∧ retains law a.i .title rules=some true ∧
      (∃ z, result a t=some z ∧ matchesDebt (atPayment f) a z claim=true) ∧
      x=excludes w (atPayment f) d := by
  cases e : result a t with
  | none => simp [consider,e]
  | some z =>
    cases h : matchesDebt (atPayment f) a z claim <;>
      simp [consider,e,h,and_assoc,eq_comm (a:=x) (b:=excludes w (atPayment f) d)]

theorem required (w f d a b p law rules claim t) :
    consider w f d a b p law rules claim t=some true ↔
      distinctFile f a=true ∧ Papers.bound a b p=true ∧ retains law a.i .title rules=some true ∧
      (∃ z, result a t=some z ∧ matchesDebt (atPayment f) a z claim=true) ∧
      f.agreement=false ∧ due w (atPayment f) d=true ∧
      ((∃ y, owes w (atPayment f) y=true ∧
        returned (atPayment f) y.available y.id f.sent=false) ∨
       (∃ e, due w (atPayment f) e=true ∧
        returned (atPayment f) e.available e.id f.told=false)) := by
  rw [considered]
  rw [eq_comm (a:=true) (b:=excludes ..)]
  simp only [excludes,Bool.and_eq_true,
    Bool.not_eq_true',and_assoc,omission]
  rfl

theorem amount (w f d a b p law rules claim t x)
    (h : consider w f d a b p law rules claim t=some x) :
    f.stop.through t=true ∧ claim.creditor=f.p.obligation.additional ∧
    claim.debtor=f.p.obligation.debt.debtor ∧ claim.units=a.paid.attributed := by
  obtain ⟨unique,i,j,k,_⟩ := (considered ..).mp h
  exact afterPayment .request w .all _ d a b p law rules _ _ _
    ((oppose_iff ..).mpr ⟨unique,i,j,k,rfl⟩)

namespace Trials
open Against Share
def file (k : Key) := {book with told:=[⟨0,2,23,1,⟨2,0⟩⟩], proof:=[⟨77,k,⟨1,0⟩,false,true⟩],sent:=[]}
def demand (f : File) := consider .claim f lack over ⟨100,0,0,0,0⟩
    ⟨40,0,0,0,0⟩ .literal [] called ⟨3,1⟩
def previous (f : File) := oppose .request .claim .all f lack over ⟨100,0,0,0,0⟩
    ⟨40,0,0,0,0⟩ .literal [] called ⟨3,1⟩
def submitted (r : Moment) := {file 22 with sent:=[⟨0,2,23,77,r⟩]}
theorem tested :
    previous (file 1)=some true ∧ demand (file 1)=some false ∧
    previous (file 22)=some false ∧ demand (file 22)=some true ∧
    previous (file 23)=some false ∧ demand (file 23)=some true ∧
    demand (file 24)=some false ∧
    demand (submitted ⟨2,0⟩)=some false ∧ demand (submitted ⟨2,1⟩)=some true ∧
    demand {file 22 with agreement:=true}=some false ∧
    demand {file 22 with joined:=[]}=some false ∧
    demand {file 22 with proof:=[⟨77,22,⟨2,1⟩,false,true⟩]}=some false ∧
    demand {file 22 with sent:=[⟨0,3,23,77,⟨2,0⟩⟩]}=some true ∧
    demand {file 22 with issues:=[]}=some false ∧
    omitted .claim (atPayment {file 22 with issues:=[]})=true ∧
    demand {file 22 with p:={book.p with amount:=39}}=none := by
  repeat' first | apply And.intro | rfl

def cut (d : Moment) :=
  let f := subsequent d
  {f with told:=[⟨0,2,22,1,⟨2,0⟩⟩],proof:=(file 23).proof}
theorem proceedings :
    demand (cut ⟨2,0⟩)=some true ∧ demand (cut ⟨2,1⟩)=some false ∧
    demand (cut ⟨2,2⟩)=some false := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Personal.Alert.Demand
