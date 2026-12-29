import Dogma.ExerciseFee



set_option autoImplicit false
namespace Dogma.Unilateral.Fees

structure Bill where
  question : Question
  fee : Fee
  deriving Repr



def parties (x y : Relation) :=
  (x.first == y.first && x.second == y.second) ||
  (x.first == y.second && x.second == y.first)

theorem sameTwo (x y) : parties x y=true ↔
    (x.first=y.first ∧ x.second=y.second) ∨ (x.first=y.second ∧ x.second=y.first) := by
  simp [parties]

def pair (v : Reading) (s : Scope) (x y : Bill) (d : AccountAt) :=
  if x.fee.id=y.fee.id ∨ x.question.c.deal≠y.question.c.deal ∨
      parties x.question.c y.question.c=false ∨ x.question.act=y.question.act ∨ EventKeys.disjoint d.notice d.paid=false then none
  else do
    let one ← charges v s x.question x.fee d
    let two ← charges v s y.question y.fee d
    return (one,two)

theorem joint (v s x y d a b) :
    pair v s x y d = some (a,b) ↔
      x.fee.id≠y.fee.id ∧ x.question.c.deal=y.question.c.deal ∧
      parties x.question.c y.question.c=true ∧ x.question.act≠y.question.act ∧
      (∀ e ∈ d.notice, ∀ p ∈ d.paid, e.uid≠p.uid) ∧
      charges v s x.question x.fee d=some a ∧ charges v s y.question y.fee d=some b := by
  rw [←EventKeys.disjoint_iff]
  unfold pair
  split
  · next bad =>
    simp
    intro h j m k g
    simp [h,j,m,k,g] at bad
  · next ok =>
    simp [not_or] at ok
    obtain ⟨h,j,m,k,g⟩ := ok
    cases charges v s x.question x.fee d <;>
      cases charges v s y.question y.fee d <;> simp [h,j,m,k,g]

theorem bilateral (v s x y d a b) (h : pair v s x y d = some (a,b)) :
    let p := x.question.c
    let q := y.question.c
    p.deal=q.deal ∧ ((p.first=q.first ∧ p.second=q.second) ∨
      (p.first=q.second ∧ p.second=q.first)) := by
  obtain ⟨_,i,j,_⟩ := (joint ..).mp h
  exact ⟨i,(sameTwo ..).mp j⟩

theorem noRepeat (v s x y d a b) (h : pair v s x y d = some (a,b))
    (e : Item Delivery) (p : Qualifies (obligation x.fee) e) :
    ¬ Qualifies (obligation y.fee) e := by
  exact fun q => (joint .. |>.mp h).1 (p.2.1.symm.trans q.2.1)



def raw (t : Moment) : List (Item Delivery) → Nat
  | [] => 0
  | e::es => (if e.time.through t then e.what.units else 0) + raw t es

theorem bound (f g : Fee) (t : Moment) (es : List (Item Delivery)) (h : f.id≠g.id) :
    volume (obligation f) t es + volume (obligation g) t es ≤ raw t es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have excl (x : (obligation f).direct e=true) (y : (obligation g).direct e=true) : False :=
      h (((direct_iff ..).mp x).2.1.symm.trans ((direct_iff ..).mp y).2.1)
    cases p : e.time.through t <;> cases u : (obligation f).direct e <;>
      cases w : (obligation g).direct e <;> simp [volume,raw,p,u,w] <;>
      first | omega | exact False.elim (excl u w)

def first : Bill := ⟨lease,{monthly with when:=.advance}⟩
def second (i : Nat) : Bill := ⟨variation,{amend with when:=.advance,id:=i}⟩
def ledger (ps : List (Item Delivery)) : AccountAt :=
  {scenario with notice:=[sent,⟨10,7,⟨5,2⟩,required variation⟩],paid:=ps}
def credited (k : Key) := {item 30 with what:={(item 30).what with forKey:=k}}

theorem assignment :
    pair .notAll .quotation first (second 3) (ledger [credited 3])=none ∧
    pair .notAll .quotation first (second 4) (ledger [credited 3])=
      some (⟨true,0,0⟩,⟨false,30,0⟩) ∧
    pair .notAll .quotation first (second 4) (ledger [credited 4])=
      some (⟨false,30,0⟩,⟨true,0,0⟩) ∧
    pair .notAll .quotation first (second 4)
      (ledger [credited 3,{credited 4 with time:=⟨6,2⟩}])=none ∧
    pair .notAll .quotation first (second 4)
      (ledger [credited 3,{credited 4 with time:=⟨6,2⟩,uid:=11}])=
      some (⟨true,0,0⟩,⟨true,0,0⟩) := by decide

def change (p q : Person) : Bill :=
  let u : Question := ⟨⟨7,⟨p,true,true⟩,⟨q,true,true⟩⟩,.alter,[⟨7,p,.alter,.agreement⟩],[],false⟩
  ⟨u,{(second 4).fee with who:=p,toWhom:=q}⟩
def entries (p q : Person) : AccountAt :=
  {scenario with
    notice:=[sent,⟨10,7,⟨5,2⟩,required (change p q).question⟩]
    paid:=[credited 3,⟨11,7,⟨6,2⟩,⟨4,p,q,.money 1,30⟩⟩]}
def both (p q : Person) := pair .notAll .quotation first (change p q) (entries p q)

theorem directions :
    charges .notAll .quotation first.question first.fee (entries 10 99)=some ⟨true,0,0⟩ ∧
    charges .notAll .quotation (change 10 99).question (change 10 99).fee (entries 10 99)=some ⟨true,0,0⟩ ∧
    both 10 99=none ∧ both 99 10=none ∧ both 20 99=none ∧
    both 10 20=some (⟨true,0,0⟩,⟨true,0,0⟩) ∧
    both 20 10=some (⟨true,0,0⟩,⟨true,0,0⟩) ∧
    pair .notAll .quotation first (change 20 10) (entries 10 20)=none ∧
    parties (ordinary true true) ⟨7,⟨10,false,true⟩,⟨20,true,true⟩⟩=false := by decide

end Dogma.Unilateral.Fees
