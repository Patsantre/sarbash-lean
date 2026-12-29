import Dogma.CoverNet
import Dogma.CompetingCreditors



set_option autoImplicit false
namespace Dogma.Redress.Release.Worth.Ending.Joint
open Exchange.Batch (Entries seen)
structure Limit where
  nominal : Nat
  room : Nat
  deriving Repr,DecidableEq

def ready (x : Request) (ys : Entries) (t : Moment) (m : Account) :=
  let s := x.a.c.facts
  let f := accounting s (seen ys t)
  s.complete==.yes && m.extra==0 && decide (count s ys t≤shortage f) &&
    decide (f.priceBack+f.benefit≤f.promised+f.spent)

def cap (x : Request) (ys : Entries) (t : Moment) :=
  let s := x.a.c.facts
  match refundCase x ys t with
  | .due _ m => if ready x ys t m then
      some (Limit.mk m.openAmount (repair s (seen ys t)-count s ys t)) else none
  | _ => none

def check (c : Limit) (r d : Nat) :=
  decide (r≤c.nominal ∧ r+d≤c.room)

def whole (c : Limit) :=
  (throughZero (min c.nominal c.room)).map fun n => (n,c.room-n)

theorem range (c r d) : (r,d) ∈ whole c ↔ check c r d=true ∧ r+d=c.room := by
  simp only [whole,List.mem_map,throughZero_iff,check,Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨n,u,rfl,rfl⟩;omega
  · intro g
    exact ⟨r,by omega,rfl,by omega⟩

theorem smaller (c r d) : check c r d=true ↔
    ∃ z,(r,z) ∈ whole c ∧ d≤z := by
  simp only [range,check,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨c.room-r,by omega⟩
  · rintro ⟨z,h⟩; omega

theorem bill (x ys t c) : cap x ys t=some c ↔
    ∃ b m, Title x ys t b ∧ payable x.a.c.facts b ys t=m ∧ ready x ys t m=true ∧
      Limit.mk m.openAmount (repair x.a.c.facts (seen ys t)-count x.a.c.facts ys t)=c := by
  have u (b m) (p : Prop) : (Title x ys t b ∧ payable x.a.c.facts b ys t=m ∧ p) ↔
       refundCase x ys t=.due b m ∧ p := by rw [justified,and_assoc]
  simp only [u]
  cases h : refundCase x ys t <;> simp [cap,h,and_assoc]

def Possible (x : Request) (ys : Entries) (t : Moment) (r d : Nat) :=
  let s := x.a.c.facts
  let f := accounting s (seen ys t)
  ∃ b m, Title x ys t b ∧ payable s b ys t=m ∧ ready x ys t m=true ∧
    f.priceBack+r≤b.units ∧ position f (count s ys t+r+d) false≤expected f

theorem accounts (x ys t c r d) (a : cap x ys t=some c) :
    check c r d=true ↔ Possible x ys t r d := by
  obtain ⟨b,m,k,z,w,v⟩ := (bill ..).mp a
  have g := (justified ..).mpr ⟨k,z⟩
  obtain ⟨e,l,_⟩ := total _ _ _ _ _ g
  have h : check c r d=true ↔
      (accounting x.a.c.facts (seen ys t)).priceBack+r≤b.units ∧
      position (accounting x.a.c.facts (seen ys t)) (count x.a.c.facts ys t+r+d) false≤
       expected (accounting x.a.c.facts (seen ys t)) := by
    rw [←v]
    simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,shortage] at w
    simp only [check,repair,shortage,position,expected,ite_false,Bool.false_eq_true,
       decide_eq_true_eq]
    omega
  constructor
  · exact fun q => ⟨b,m,k,z,w,h.mp q⟩
  rintro ⟨b',m',k',z',_,r1,r2⟩
  have eq := (justified ..).mpr ⟨k',z'⟩
  rw [g] at eq
  cases eq
  exact h.mpr ⟨r1,r2⟩

theorem onePlan (x ys t c r d) (a : cap x ys t=some c) :
    (r,d) ∈ whole c ↔ Possible x ys t r d ∧
      position (accounting x.a.c.facts (seen ys t)) (count x.a.c.facts ys t+r+d) false=
        expected (accounting x.a.c.facts (seen ys t)) := by
  rw [range,accounts x ys t c r d a,justEnough]
  obtain ⟨_,m,_,_,w,rfl⟩ := (bill ..).mp a
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at w
  simp only [repair,w.2,true_and]
  apply and_congr_right; intro _; omega

theorem paidUp (c : Limit) (h : c.room=0) (r d) :
    check c r d=true ↔ r=0 ∧ d=0 := by simp [check,h];omega
end Dogma.Redress.Release.Worth.Ending.Joint
