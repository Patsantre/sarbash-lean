import EqCCompare
import EqCOld
import EqCFacts
set_option autoImplicit false
namespace Compare.C
open Life Life.Model
open Obligations.Surety (DemandFacts)

def Selected (p : Rules) (x : Surety.Position) :=
  Surety.gate p.reading.filters x.response.ground x.remedies.bar

theorem equations {h : History} {p : Rules} {b : Ledger.Book} {last : Bool}
    {s : Surety.Report} {x : Surety.Position}
    (ok : Surety.evaluate h (facts h p b last) = .ok s)
    (which : x = s.original ∨ x = s.incoming) :
    x.covered = Surety.covered s.contract (facts h p b last) x.cover ∧
    x.maximum = Surety.maximum
      (Surety.access s.contract x.cover x.covered x.breach (Selected p x))
      x.covered x.remedies.base ∧
    x.remedies = Surety.remedies h (facts h p b last) s.facts x.person ∧
    x.response = Surety.response h.asOf (facts h p b last) s.facts x.person := by
  obtain ⟨v,_,rfl⟩ := Surety.evaluated ok
  rcases which with rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem money {h : History} {p : Rules} {b : Ledger.Book} {last : Bool}
    {s : Surety.Report} {x : Surety.Position} {c : Surety.Contract}
    (ok : Surety.evaluate h (facts h p b last) = .ok s)
    (which : x = s.original ∨ x = s.incoming) (pol : s.contract = some c)
    (yes : x.cover.value = some true) :
    x.covered = some (min (c.limit - b.creditedBy .surety) b.remaining) ∧
    (estimate p b s x).covered = some (min (c.limit - b.creditedBy .surety) b.remaining) := by
  have eq := (equations ok which).1
  have cv : x.covered = some (min (c.limit - b.creditedBy .surety) b.remaining) := by
    by_cases z : b.remaining = 0 <;>
      simp [eq,pol,Surety.covered,facts,yes,z,Surety.capacity]
  refine ⟨cv,?_⟩
  by_cases full : c.limit = b.creditedBy .surety <;> simp [estimate,pol,Option.any,cv,full]

theorem base_eq {h : History} {p : Rules} {b : Ledger.Book} {last : Bool}
    {s : Surety.Report} {x : Surety.Position} {u : Portion}
    (ok : Surety.evaluate h (facts h p b last) = .ok s)
    (which : x = s.original ∨ x = s.incoming)
    (portionOK : portion b s x.person = some u) :
    x.remedies.base = some u.high ∧ u.high = min u.asked b.remaining ∧
    b.remaining = u.prior - u.credited := by
  obtain ⟨d,l,dem,who,_,_,_,_,asked,_,le,pay,_,hi⟩ := portionSource portionOK
  have balance : b.remaining = u.prior-u.credited := by rw [pay,Nat.sub_sub_self le]
  have top : u.high = min u.asked b.remaining := by rw [hi,← balance]
  refine ⟨?_,top,balance⟩
  rw [(equations ok which).2.2.1,top,asked]
  simp only [Surety.remedies,dem,who,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  split <;> try rfl
  split <;> rfl

theorem order_bounds (d x r : Nat) (size : d ≤ r) : d-x ≤ min d (r-x) := by omega

theorem clip (a b c : Nat) (le : a ≤ b) :
    min a (min c b) = min a c ∧ min b (min c b) = min b c := by omega


theorem subBounds {h : History} {p : Rules} {b : Ledger.Book} {last : Bool}
    {s : Surety.Report} {x : Surety.Position} {c : Surety.Contract} {u : Portion}
    (ok : Surety.evaluate h (facts h p b last) = .ok s)
    (which : x = s.original ∨ x = s.incoming) (pol : s.contract = some c)
    (sub : c.subsidiary = true) (yes : x.cover.value = some true)
    (br : x.breach = some true) (pass : Selected p x = .pass)
    (portionOK : portion b s x.person = some u) :
    let m := min (c.limit - b.creditedBy .surety) b.remaining
    (estimate p b s x).low = some (min (u.asked-u.credited) m) ∧
    (estimate p b s x).high = some (min (min u.asked b.remaining) m) := by
  have cv := (money ok which pol yes).1
  obtain ⟨base,top,_⟩ := base_eq ok which portionOK
  obtain ⟨_,_,_,_,_,_,_,_,_,size,_,_,lo,hi⟩ := portionSource portionOK
  let m := min (c.limit - b.creditedBy .surety) b.remaining
  have ll : u.low ≤ u.high := by rw [lo,hi]; exact order_bounds _ _ _ size
  have ma : x.maximum = some (min m u.high) := by
    rw [(equations ok which).2.1,pol,cv,br,pass,base]
    change Surety.maximum (Surety.access (some c) x.cover (some m) (some true) .pass) (some m) (some u.high) = _
    by_cases z : m = 0
    · simp [Surety.maximum,Surety.access,yes,z]
    · change Surety.maximum (Surety.access (some c) x.cover (some m) (some true) .pass) (some m) (some u.high) = _
      simp [Surety.maximum,Surety.access,yes,z,sub]
  change (estimate p b s x).low = some (min (u.asked-u.credited) m) ∧
    (estimate p b s x).high = some (min (min u.asked b.remaining) m)
  rw [← lo,← top]
  unfold Selected at pass
  simp [estimate,pol,sub,Option.any,pass,Surety.Gate.value,portionOK,ma,restrictKnown]
  by_cases z : c.limit = b.creditedBy .surety
  · have zz : m = 0 := by simp [m,z]
    simp [z,zz]
  · have cp := clip u.low u.high m ll
    by_cases y : min m u.high = 0
    · simpa [z,y] using cp
    · simpa [z,y] using cp



def Matches (h : History) (c : Surety.Contract) (x : Surety.Position) (k : Policy) : Prop :=
  k = ⟨h.terms.debt,c.issued.id,x.person,h.terms.creditor,h.terms.surety,
       c.issued.day,c.limit,c.subsidiary⟩

theorem joinParts {h : History} {p : Rules} {b : Ledger.Book} {last : Bool}
    {s : Surety.Report} {x : Surety.Position} {c : Surety.Contract} {u : Portion}
    {k : Policy} {j : Journal} {f : DemandFacts}
    (ok : Surety.evaluate h (facts h p b last) = .ok s)
    (which : x = s.original ∨ x = s.incoming) (pol : s.contract = some c)
    (sub : c.subsidiary = true) (yes : x.cover.value = some true)
    (br : x.breach = some true) (pass : Selected p x = .pass)
    (portionOK : portion b s x.person = some u)
    (same : Matches h c x k) (sep : k.Separate) (start : k.issued ≤ h.asOf)
    (spent : k.used h.asOf j = b.creditedBy .surety)
    (ready : k.route.ready f = true) (clean : f.directlyRecoverable = 0) :
    Portions k h.asOf j f (estimate p b s x) u.prior u.asked u.credited := by
  obtain ⟨_,_,_,_,_,_,_,_,_,size,_,paid,_,_⟩ := portionSource portionOK
  have le : u.credited ≤ u.prior := by rw [paid]; exact Nat.sub_le ..
  obtain ⟨lo,hi⟩ := subBounds ok which pol sub yes br pass portionOK
  have bal := (base_eq ok which portionOK).2.2
  have lim : k.limit = c.limit := by rw [show k = _ from same]
  apply compareParts sep start size le ready clean
  · rw [lim,spent,← bal]; exact lo
  · rw [lim,spent,← bal]; exact hi

theorem joinDirect {h : History} {p : Rules} {b : Ledger.Book} {last : Bool}
    {s : Surety.Report} {x : Surety.Position} {c : Surety.Contract}
    {k : Policy} {j : Journal}
    (ok : Surety.evaluate h (facts h p b last) = .ok s)
    (which : x = s.original ∨ x = s.incoming) (pol : s.contract = some c)
    (direct : c.subsidiary = false) (yes : x.cover.value = some true)
    (br : x.breach = some true) (same : Matches h c x k)
    (sep : k.Separate) (start : k.issued ≤ h.asOf)
    (spent : k.used h.asOf j = b.creditedBy .surety) :
    Available k h.asOf j b.remaining {} (estimate p b s x) := by
  let m := min (c.limit - b.creditedBy .surety) b.remaining
  have cv : x.covered = some m := (money ok which pol yes).1
  have ma : x.maximum = some m := by
    rw [(equations ok which).2.1,pol,cv,br]
    by_cases z : m = 0 <;> simp [Surety.maximum,Surety.access,yes,z,direct]
  have av : k.route.available {} b.remaining = b.remaining := by
    rw [show k = _ from same]
    simp [Policy.route,direct,Obligations.Surety.Route.available,Obligations.Surety.Route.ready]
  have lim : k.limit = c.limit := by rw [show k = _ from same]
  apply fixed sep start
  · rw [lim,spent,av]
    by_cases full : c.limit = b.creditedBy .surety
    · simp [estimate,pol,Option.any,full]
    · change _ = some m
      by_cases z : m = 0 <;> simp [estimate,pol,Option.any,direct,ma,z,full]
  · simp [estimate,pol,Option.any,direct,ma]
    split <;> rfl
end Compare.C
