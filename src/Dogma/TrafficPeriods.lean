import Dogma.MonthlyBill



set_option autoImplicit false
namespace Dogma.Exchange.Traffic

theorem stable {xs t u} {e h : Item Delivery}
    (a : Trace.Admissible (visible xs t)) (b : Trace.Admissible (visible xs u))
    (x : e∈visible xs t) (y : h∈visible xs u) (eq : e.uid=h.uid) : e=h := by
  simp only [visible,List.mem_filter] at x y
  by_cases p : t.through u=true
  · have q : e.time.through u=true := by
      have k := x.2
      simp only [Moment.through_iff] at *; omega
    exact Trace.unique_id b (List.mem_filter.mpr ⟨x.1,q⟩) (List.mem_filter.mpr y) eq
  · have q : h.time.through t=true := by
      have k := y.2
      simp only [Moment.through_iff] at *; omega
    exact Trace.unique_id a (List.mem_filter.mpr x) (List.mem_filter.mpr ⟨y.1,q⟩) eq

def both (a c : Tariff) (xs : List (Item Delivery)) (t u : Moment) := do
  if a.pairing.first==c.pairing.first && a.pairing.second.key != c.pairing.second.key &&
      a.closes.earlier c.begins then
    let p ← count a xs t
    let q ← count c xs u
    some (p,q)
  else none

theorem two (a c xs t u p q) : both a c xs t u=some (p,q) ↔
    a.pairing.first=c.pairing.first ∧ a.pairing.second.key≠c.pairing.second.key ∧
    a.closes.earlier c.begins=true ∧ count a xs t=some p ∧ count c xs u=some q := by
  unfold both
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    cases _k : count a xs t <;> cases _j : count c xs u <;>
      simp [h.1.1,h.1.2,h.2,bind,Option.bind]
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    exact iff_of_false (by simp) (fun r => h ⟨⟨r.1,r.2.1⟩,r.2.2.1⟩)

theorem oncePerSession {a c xs t u b n d k} (r : both a c xs t u=some ((b,n),(d,k)))
    (e h : Item Delivery) (x : e∈month a (visible xs t)) (y : h∈month c (visible xs u)) :
    e.uid≠h.uid := by
  obtain ⟨_,_,p,l,g⟩ := (two ..).mp r
  intro same
  obtain ⟨i,v⟩ := List.mem_filter.mp x
  obtain ⟨j,w⟩ := List.mem_filter.mp y
  have eq := stable ((bill ..).mp l).2.1 ((bill ..).mp g).2.1 i j same
  subst h
  simp only [Moment.inside,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at v w p
  omega

theorem oncePerPayment {a c xs t u b n d k} (r : both a c xs t u=some ((b,n),(d,k)))
    (e h : Item Delivery) (x : e∈afterMonth a (visible xs t)) (y : h∈afterMonth c (visible xs u))
    (pay : b.direct e=true) (other : d.direct h=true) : e.uid≠h.uid := by
  obtain ⟨_,p,_,l,g⟩ := (two ..).mp r
  intro same
  have i := (List.mem_filter.mp x).1
  have j := (List.mem_filter.mp y).1
  have eq := stable ((bill ..).mp l).2.1 ((bill ..).mp g).2.1 i j same
  subst h
  rw [separate _ _ _ _ _ _ _ _ _ _ _ l g p pay] at other; contradiction

def overlap := {nextPlan with begins:=dataPlan.closes}
def edge := [sent service 4 1 dataPlan.closes]
def paidAgain := traffic++[eight,sent nextPlan.pairing.second 8 6 ⟨60,1⟩]

theorem conflict :
    test edge ⟨31,1⟩ dataPlan=some (12,12) ∧
    test edge ⟨60,1⟩ overlap=some (12,12) ∧
    both dataPlan overlap edge ⟨31,1⟩ ⟨60,1⟩=none ∧
    both dataPlan nextPlan edge ⟨31,1⟩ ⟨60,1⟩=
      some ((price 12,⟨0,12,0⟩),(nextPlan.pairing.second,⟨0,0,0⟩)) ∧
    both dataPlan nextPlan paidAgain ⟨31,1⟩ ⟨60,1⟩=
      some ((price 21,⟨8,13,0⟩),({price 12 with key:=10},⟨8,4,0⟩)) ∧
    both dataPlan {nextPlan with pairing:=dataPlan.pairing} paidAgain ⟨31,1⟩ ⟨60,1⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Exchange.Traffic
