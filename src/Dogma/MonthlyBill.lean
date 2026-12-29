import Dogma.Reciprocal




set_option autoImplicit false
namespace Dogma.Exchange.Traffic

def visible (xs : List (Item Delivery)) (t : Moment) :=
  xs.filter fun e => e.time.through t
def afterMonth (a : Tariff) (xs : List (Item Delivery)) :=
  xs.filter fun e => a.closes.earlier e.time

def count (a : Tariff) (xs : List (Item Delivery)) (t : Moment) := do
  let b ← invoice a (visible xs t) t
  return (b,balance b t (afterMonth a (visible xs t)))

theorem bill (a xs t b k) : count a xs t=some (b,k) ↔
    Linked a.pairing ∧ Trace.Admissible (visible xs t) ∧
    a.begins.through a.closes=true ∧ a.closes.earlier t=true ∧
    (∃ n, Received a.pairing.first a.closes (month a (visible xs t)) n ∧
      {a.pairing.second with units:=n*a.unitCost}=b) ∧
    ∃ p, Received b t (afterMonth a (visible xs t)) p ∧ Balances b.units p k := by
  have h : count a xs t=some (b,k) ↔ invoice a (visible xs t) t=some b ∧
      balance b t (afterMonth a (visible xs t))=k := by
    cases q : invoice a (visible xs t) t <;> simp [count,q,bind,Option.bind,pure]
    rintro rfl; rfl
  rw [h,tariff_iff,balance_iff]
  simp only [and_assoc]

theorem onlyAfter (a xs t e) :
    e∈afterMonth a (visible xs t) ↔
      e∈xs ∧ a.closes.earlier e.time=true ∧ e.time.through t=true := by
  simp [afterMonth,visible,List.mem_filter,and_assoc,and_left_comm,and_comm]

theorem separate (a xs t b k c ys u d n e)
    (p : count a xs t=some (b,k)) (q : count c ys u=some (d,n))
    (diff : a.pairing.second.key≠c.pairing.second.key) (ok : b.direct e=true) :
    d.direct e=false := by
  obtain ⟨_,_,_,_,⟨_,_,rfl⟩,_⟩ := (bill ..).mp p
  obtain ⟨_,_,_,_,⟨_,_,rfl⟩,_⟩ := (bill ..).mp q
  simp [Bond.direct] at ok
  rw [←Bool.not_eq_true]
  intro y
  simp [Bond.direct] at y
  simp_all

theorem byCut (a xs ys t) (h : visible xs t=visible ys t) :
    count a xs t=count a ys t := by simp [count,h]

def eight := sent (price 21) 8 5 ⟨31,1⟩
def nextPlan := {dataPlan with pairing:={dataPlan.pairing with second:={price 0 with key:=10}},begins:=⟨31,0⟩,closes:=⟨60,0⟩}
def test (xs : List (Item Delivery)) (u : Moment := ⟨31,1⟩) (a := dataPlan) :=
  (count a xs u).map (fun v => (v.1.units,v.2.openAmount))

theorem monthBill :
    test traffic ⟨30,9⟩=none ∧ test traffic ⟨31,0⟩=some (21,21) ∧
    test ([{eight with time:=⟨0,1⟩}]++traffic)=some (21,21) ∧
    test (traffic++[eight])=some (21,13) ∧
    test (traffic++[{eight with what:={eight.what with recipient:=42}}])=some (21,21) ∧
    test (traffic++[eight,eight])=none ∧
    test (traffic++[eight,{eight with time:=⟨31,2⟩}])=some (21,13) ∧
    test (traffic++[eight,{eight with time:=⟨31,2⟩}]) ⟨31,2⟩=none ∧
    test (traffic++[eight]) ⟨60,1⟩ nextPlan=some (12,12) ∧
    test (traffic++[eight,{eight with uid:=6,time:=⟨60,1⟩}]) ⟨60,1⟩ nextPlan=some (12,12) ∧
    test (traffic++[eight,sent nextPlan.pairing.second 8 6 ⟨60,1⟩]) ⟨60,1⟩ nextPlan=some (12,4) ∧
    test []=some (0,0) := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Traffic
