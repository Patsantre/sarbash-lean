import Ledger
import G02
import LedgerRefusal



set_option autoImplicit false

namespace Life.Ledger.Bridge

theorem pending_1095 {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) (pending : Nat) :
    b.remaining = B.M1095.score ⟨h.terms.principal, b.credited, pending, false⟩ false := by
  have hb := (evaluate_sound ok).1.balance.allocation
  simp [B.M1095.score, B.M1095.basis, B.amount, Money] at *
  omega


theorem solid_1140 {h : History} {a : Assumptions} {b : Book}
    (ok : evaluate h a = .ok b) :
    b.remaining = B.M1140.score ⟨h.terms.principal, b.credited, true⟩ false ∧
    (b.remaining ≠ B.M1140.score ⟨h.terms.principal, b.credited, true⟩ true ↔
      0 < b.credited) := by
  have hb := (evaluate_sound ok).1.balance.allocation
  simp [B.M1140.score, B.M1140.basis, B.amount, Money] at *
  omega

theorem thirds_1152 {capital interest : Nat} {s : Split}
    (ok : equalShares (capital + interest) 3 = .ok s) :
    s.others = B.M1152.score ⟨capital, interest, false, 0, false⟩ false ∧
    s.others = 2 * s.own := by
  have hx := shares_exact ok
  unfold equalShares at ok
  split at ok
  · contradiction
  · split at ok
    · cases Except.ok.inj ok
      simp [B.M1152.score, B.M1152.basis, B.amount, Money] at *
      omega
    · contradiction



theorem matched_1179 {t : Terms} {q : Qualifier} {u v : Book} {e : Event}
    {against declarant : Person} {work : Money} {s : String}
    (ok : step t q u e = .ok v)
    (ep : e.fact = .offsetApplied against (min u.remaining work))
    (dq : q (priorHistory t u e) u e = .offset declarant s) :
    v.offset - u.offset =
      B.M1179.score ⟨u.remaining, work, true, true, true, false⟩ false ∧
    v.remaining + (v.offset - u.offset) = u.remaining := by
  have ho := offset_step ok ep dq
  simp [B.M1179.score, B.M1179.basis, B.amount, Money] at *
  omega



def awards (r : Except Gap (Person × Money)) (d : Person) (x : Money) : Bool :=
  match r with
  | .ok (debtor, amount) => debtor == d && amount == x
  | .error _ => false

theorem part_2764 {t : Terms} {b : Book} {l : Line} {x : Nat}
    (business : t.business = true)
    (paid : l.event.fact = .paid t.incoming t.creditor t.original x)
    (expense : l.bearer = some t.incoming) (left : b.remaining ≠ 0)
    (positive : l.credited ≠ 0) :
    awards (entitlement t b l (.incomingRight l.credited false)) t.original l.credited =
      BoundaryC.M2764.positive true false false false ∧
    awards (entitlement t b l (.incomingRight l.credited true)) t.original l.credited =
      BoundaryC.M2764.rival true false false false := by
  simp [awards, entitlement, business, attribution, paid, expense, left, positive,
    Path.pool, BoundaryC.M2764.positive, BoundaryC.M2764.rival,
    pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem whole_2768B {t : Terms} {b : Book} {l : Line} {n x : Nat}
    (business : t.business = true) (different : t.incoming ≠ t.original)
    (paid : l.event.fact = .paid t.incoming t.creditor t.original x)
    (expense : l.bearer = some t.incoming)
    (complete : b.remaining = 0) (alone : b.credited = l.credited)
    (size : l.credited = 2*n) (pos : 0 < n) :
    awards (entitlement t b l (.incomingRight (2*n) true)) t.original (2*n) =
        BoundaryC.M2768B.positive true false ∧
    awards (entitlement t b l .equalPair) t.original (2*n) =
        BoundaryC.M2768B.rival true false := by
  obtain ⟨half, full, _⟩ := competing_bases business different paid expense complete alone size pos
  have ne : n ≠ 2*n := by omega
  simp [awards, half, full, ne, BoundaryC.M2768B.positive, BoundaryC.M2768B.rival]




theorem available_1628 {t : Terms} {q : Qualifier} {u v : Book} {e : Event}
    {id : EventId} (ok : step t q u e = .ok v)
    (fact : e.fact = .remedies id u.remaining 0 false) (positive : 0 < u.remaining) :
    SarbashR2.pair1628 true true false true false false = (false, true) ∧
    v.remaining = u.remaining ∧ v.remaining > 0 := by
  have rest := (nonmonetary_step ok (by intros; rw [fact]; simp)
    (by intros; rw [fact]; simp)).1
  exact ⟨SarbashR2.witness1628, rest, rest.symm ▸ positive⟩

def refusalExample (offered : Bool) : History :=
  let opened : Event := ⟨1, 7, 1, 0, .opened⟩
  let agreed : Event := ⟨2, 7, 2, 0, .agreed .creditorAndIncoming false offered⟩
  let refusal : Event := ⟨3, 7, 3, 0, .releaseDeclined 2 true⟩
  ⟨⟨7, 10, 20, 30, 40, 100, true⟩, 3, [opened, agreed] ++ if offered then [refusal] else []⟩

def refusalBalance (offered : Bool) : Option Money :=
  match evaluate (refusalExample offered) ⟨some 3, fun _ _ _ => .unknown "нет квалификации"⟩ with
  | .ok b => some b.remaining
  | .error _ => none

theorem same_money_2761 :
    refusalBalance false = some 100 ∧ refusalBalance true = some 100 ∧
    R2Extension.enlarged false false false = some true ∧
    R2Extension.enlarged false true true = none :=
  ⟨rfl, rfl, R2Extension.distinctHistories.2.2.2.1, R2Extension.distinctHistories.2.2.2.2⟩

end Life.Ledger.Bridge
