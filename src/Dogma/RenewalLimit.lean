import Dogma.RenewalRent
set_option autoImplicit false
namespace Dogma.Renewal.Security
open Rent Dogma.Backing

def linked (p : Pact) (m : Obligations.Security.Method) (byWhom id n : Nat) : Instrument :=
  let a := p.first.b
  ⟨id,⟨a,m,byWhom,a.creditor,a.key,a.deal⟩,n⟩



def leftFor (p : Pact) (x : File) (z : Outcome) (k prior : Nat) :=
  if z=.linked ∧ p.second.b.key=k then some (x.item.limit-prior) else none

theorem remaining (p x z k prior n) :
    leftFor p x z k prior=some n ↔ z=.linked ∧ p.second.b.key=k ∧
      (n+min x.item.limit prior=x.item.limit) := by
  unfold leftFor;split
  · rename_i h;simp [h.1,h.2];omega
  · rename_i h;simp;intro a b;exact False.elim (h ⟨a,b⟩)

def signed (correct : Bool) (d : Moment) (ok : Bool) : Assent :=
  ⟨14,7,if correct then 8 else 10,6,3,d,ok,(lease 100000 true true).first,true,
    (lease 100000 true true).second,due,.surety,50000⟩
def file (p : Pact) (xs : List Assent) :=
  File.mk (linked p .surety 6 14 50000) true xs .ordinary
def collateral (p : Pact) (xs : List Assent) :=
  File.mk (linked p .pledge 9 15 60000) true xs .ordinary

def bank (n : Nat) (xs : List Assent) (prior : Nat) :=
  let p := lease n true true
  let w := file p xs
  let z := effectAt .signatories .strict p due w
  let cap := leftFor p w z p.second.b.key prior
  let pledge := effectAt .signatories .strict p due (collateral p xs)
  [cap.isSome.toNat,cap.getD 0,(pledge== .linked).toNat,(leftFor p w z p.first.b.key prior).isSome.toNat]

theorem bankTerms (n : Nat) (xs : List Assent) (h : 0<n) :
    let p := lease n true true
    let x := file p xs
    effectAt .signatories .strict p due x=.linked ↔ ∃ a ∈ xs, Assents p x.item a := by
  dsimp only
  have a : Within .strict (lease n true true) due (file (lease n true true) xs) :=
    ⟨rfl,by exact (Backing.attaches_iff _).mp rfl,by change (Obligations.Security.Method.surety)≠.independentGuarantee;decide,
     (replaced ..).mpr ⟨h,rfl,rfl,rfl⟩,by simp [file]⟩
  exact (outsideParty _ _ _ _ a rfl rfl (by change (2:Nat)≠6;decide)).1

def single (present correct : Bool) (d : Nat) (ok : Bool) :=
  if present then [signed correct ⟨d,0⟩ ok] else []
def trial (present correct : Bool) (d : Nat) (ok : Bool) (prior : Nat) :=
  bank (balance money due [paid]).openAmount (single present correct d ok) prior

theorem fixed (n : Nat) (h : 0<n) (v u : Bool) (d : Nat) (k : Bool) (prior : Nat) :
    bank n (single v u d k) prior=
      if v=true ∧ u=true ∧ d≤10 ∧ k=true then [1,50000-prior,0,0] else [0,0,0,0] := by
  let p := lease n true true
  have q : renew .strict p due=true := (replaced ..).mpr ⟨h,rfl,rfl,rfl⟩
  have t : Moment.through ⟨d,0⟩ due=decide (d≤10) := by
    apply Bool.eq_iff_iff.mpr
    rw [Moment.through_iff,decide_eq_true_eq];simp [due];omega
  have y : tied p (file p (single v u d k))=true := by rw [tied,Bool.and_eq_true,beq_iff_eq];exact ⟨rfl,rfl⟩
  have b : tied p (collateral p (single v u d k))=true := by rw [tied,Bool.and_eq_true,beq_iff_eq];exact ⟨rfl,rfl⟩
  unfold bank
  simp only [show lease n true true=p from rfl,effectAt,y,b,q]
  by_cases w : d≤10 <;> cases v <;> cases u <;> cases k <;>
    simp [file,collateral,linked,shape,Carry.continueWith,accepts,agreesTo,
      single,signed,consented,t,w,leftFor,p,lease,money,work,Cession.Trials.claim] <;> rfl
end Dogma.Renewal.Security
