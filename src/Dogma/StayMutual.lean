import Dogma.StayHistory



set_option autoImplicit false
namespace Dogma.Personal.Stop.Ordinary
open Offset

def paper (a b : Claim) (s k : Moment) (id n : Nat) : Item Statement :=
  ⟨id,b.b.deal,s,⟨a.b.creditor,b.b.creditor,a.b.key,b.b.key,n,some k⟩⟩

def file (a b : Claim) (s k : Moment) (id n : Nat) (who : By) : Pair :=
  ⟨b,a,match who with
    | .creditor => paper a b s k id n
    | .debtor => paper b a s k id n,none⟩

def ordinary (x : Claim) (k : Moment) :=
  x.b.conduct = .doAct ∧ (x.permittedEarly=true ∨ Mature k x.term) ∧ x.bars=[] ∧
  ¬ ∃ e, x.expiry=some e ∧ e.earlier k=true

def Common (a b : Claim) (s k t : Moment) (n : Nat) :=
  a.b.debtor=b.b.creditor ∧ a.b.creditor=b.b.debtor ∧
  a.b.creditor≠b.b.creditor ∧ a.b.key≠b.b.key ∧
  a.b.object=b.b.object ∧
  ((∃ c, a.b.object=.money c) ∨ (∃ i, a.b.object=.thing i) ∧ a.fungible=true ∧ b.fungible=true) ∧
  ordinary a k ∧ ordinary b k ∧ s.through k=true ∧ k.through t=true ∧ 0<n

theorem mirror (a b s k t n) (h : Common a b s k t n) : Common b a s k t n := by
  obtain ⟨d,c,m,l,u,g,p,q,w⟩ := h
  exact ⟨c.symm,d.symm,Ne.symm m,Ne.symm l,u.symm,
    by rw [←u];exact g.imp_right (fun z => ⟨z.1,z.2.2,z.2.1⟩),q,p,w⟩

theorem one (a b s k t id n) :
    Eligible {} (file a b s k id n .creditor) t ↔ Common a b s k t n := by
  simp [Eligible,file,paper,Identified,Direction,Clear,operative,Common,ordinary]
  constructor
  · rintro ⟨⟨m,_,l,u,v,p⟩,⟨d,c⟩,e,g,x,y,w,z,i,j,o,r⟩
    exact ⟨d,c,m,l,e,g,⟨v,w,i,o⟩,⟨u,z,j,r⟩,x,y,p⟩
  · rintro ⟨d,c,m,l,e,g,⟨v,w,i,o⟩,⟨u,z,j,r⟩,x,y,p⟩
    exact ⟨⟨m,c ▸ m,l,u,v,p⟩,⟨d,c⟩,e,g,x,y,w,z,i,j,o,r⟩

theorem both (a b s k t id n who z) (pos : 0<z) :
    posted {} (file a b s k id n who) t who=z ↔
      Common a b s k t n ∧ z=min (min a.b.units b.b.units) n := by
  rw [posted_history _ _ _ _ _ pos]
  cases who with
  | creditor => exact and_congr_left' (one a b s k t id n)
  | debtor =>
    change Eligible {} (file b a s k id n .creditor) t ∧ _ ↔ _
    rw [one]
    exact and_congr_left' ⟨mirror b a s k t n,mirror a b s k t n⟩

theorem mayChoose (a b s k t id n who)
    (u : Common a b s k t n) (p : 0<a.b.units) (q : 0<b.b.units) :
    posted {} (file a b s k id n who) t who=min (min a.b.units b.b.units) n := by
  have z := u.2.2.2.2.2.2.2.2.2.2
  exact (both _ _ _ _ _ _ _ _ _ (by omega)).mpr ⟨u,rfl⟩

def first : Claim := {b:=loan 7 50,term:=.on ⟨4,2⟩}
def second : Claim := {b:={loan 8 30 with debtor:=1,creditor:=0,deal:=12},term:=.on ⟨4,3⟩}
def checkAt (who : By) (b := second) (m := 3) :=
  posted {} (file first b ⟨4,1⟩ ⟨4,m⟩ 33 13 who) ⟨4,5⟩ who

theorem examples :
    checkAt .creditor=13 ∧ checkAt .debtor=13 ∧
    checkAt .creditor second 2=0 ∧ checkAt .debtor second 2=0 ∧
    checkAt .debtor {second with b:={second.b with object:=.money 2}}=0 ∧
    checkAt .creditor {second with b:={second.b with creditor:=9}}=0 ∧
    checkAt .creditor {second with bars:=[.agreement]}=0 ∧
    checkAt .debtor {second with expiry:=some ⟨4,2⟩}=0 := by decide

end Dogma.Personal.Stop.Ordinary
