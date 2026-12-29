import Call
import Scope


set_option autoImplicit false
namespace Life.Model

theorem eachMark {t : Terms} {p : Rules} {xs : List Event}
    (ok : markFaults t p xs = none) {e : Event} (mem : e ∈ xs) :
    markFault t p e = none := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [markFaults] at ok
    split at ok
    · contradiction
    rcases List.mem_cons.mp mem with rfl | tail
    · assumption
    exact ih ok tail

theorem visibleTypes {i : Input} {a : Answer} (d : Derivation i a)
    {e : Event} (mem : e ∈ a.h.events) :
    (∀ l, i.rules.link = some l → l.call = e.id →
      ∃ n, e.fact = .demand a.h.terms.surety n) ∧
    (∀ r ∈ i.rules.reimbursements, r.payment = e.id →
      ∃ payer dest who n, e.fact = .paid payer dest who n ∧ dest ≠ a.h.terms.creditor) := by
  have mark := eachMark d.marks mem
  rw [d.reading] at mark
  simp only [markFault] at mark
  split at mark
  · contradiction
  next call =>
    split at mark
    · contradiction
    next paid =>
      constructor
      · intro l link named
        cases hf : e.fact <;> simp [link,named,hf,Option.any] at call
        exact ⟨_, by rw [call]⟩
      · intro r belongs named
        have tagged : i.rules.reimbursements.any (fun k => k.payment == e.id) = true :=
          List.any_eq_true.mpr ⟨r,belongs,by simp [named]⟩
        cases hf : e.fact <;> simp [tagged,hf] at paid
        exact ⟨_,_,_,_,rfl,paid⟩




theorem allocationBounds {r d x : Nat} (size : d ≤ r) (paid : x ≤ r) (cap : Money) :
    (∀ u, VScope.allocation r d x u →
        min (d-x) cap ≤ min (d-u) cap ∧ min (d-u) cap ≤ min (min d (r-x)) cap) ∧
    (∃ u, VScope.allocation r d x u ∧ min (d-u) cap = min (d-x) cap) ∧
    (∃ u, VScope.allocation r d x u ∧ min (d-u) cap = min (min d (r-x)) cap) := by
  obtain ⟨bound,⟨u,s,lo⟩,⟨v,t,hi⟩⟩ := VScope.interval size paid
  refine ⟨?_,⟨u,s,by rw [lo]⟩,⟨v,t,by rw [hi]⟩⟩
  intro w allowed
  have := bound w allowed
  omega

theorem portionSource {b : Ledger.Book} {s : Surety.Report} {who : Person} {u : Portion}
    (ok : portion b s who = some u) :
    ∃ d l, s.facts.demand = some d ∧ d.person = who ∧ d.sent.id = u.demand ∧
      b.lookup d.sent.id = some l ∧ l.event = d.sent ∧ u.prior = l.prior ∧
      u.asked = d.amount ∧ u.asked ≤ u.prior ∧ b.remaining ≤ u.prior ∧
      u.credited = u.prior - b.remaining ∧ u.low = u.asked - u.credited ∧
      u.high = min u.asked (u.prior - u.credited) := by
  cases hd : s.facts.demand with
  | none => simp [portion,hd] at ok
  | some d =>
    cases hl : b.lookup d.sent.id with
    | none =>
      by_cases ne : d.person = who <;> simp [portion,hd,hl,ne] at ok
    | some l =>
      simp [portion,hd,hl] at ok
      split at ok
      next name =>
        split at ok
        · contradiction
        next valid =>
          simp at valid
          cases ok
          refine ⟨d,l,rfl,name,rfl,hl,valid.1.1,rfl,rfl,valid.1.2,valid.2,rfl,rfl,?_⟩
          change min d.amount b.remaining = min d.amount (l.prior - (l.prior - b.remaining))
          rw [Nat.sub_sub_self valid.2]
      contradiction

theorem restrictKnown (m n : Money) :
    restrictAmount (some m) n = some (min n m) := by
  by_cases h : n = 0 <;> simp [restrictAmount,h]

theorem fixedVerdict {v : Estimate} {n l h : Money}
    (lo : v.low = some l) (hi : v.high = some h) {r : Bool}
    (known : v.within n = some r) :
    ∀ m, l ≤ m → m ≤ h → decide (n ≤ m) = r := by
  simp only [Estimate.within,fitsAmount,lo,hi,Option.map] at known
  split at known
  · next same =>
    have eq : decide (n ≤ l) = decide (n ≤ h) := by simpa only [beq_iff_eq,Option.some.injEq] using same
    cases known
    intro m low high
    by_cases z : n ≤ l
    · simp [z,Nat.le_trans z low]
    have nh : ¬ n ≤ h := by simpa [z] using eq
    simp [z,show ¬ n ≤ m from fun hm => nh (Nat.le_trans hm high)]
  contradiction

theorem cappedAtZero (p : Rules) (b : Ledger.Book) (s : Surety.Report) (x : Surety.Position)
    {k : Surety.Contract} (policy : s.contract = some k)
    (used : b.creditedBy .surety = k.limit) :
    (estimate p b s x).covered = some 0 ∧ (estimate p b s x).certain = some 0 := by
  simp [Estimate.certain,estimate,policy,used,Option.any]

theorem failedGate (p : Rules) (b : Ledger.Book) (s : Surety.Report) (x : Surety.Position)
    {k : Surety.Contract} (policy : s.contract = some k) (sub : k.subsidiary = true)
    (failed : (Surety.gate p.reading.filters x.response.ground x.remedies.bar).value = some false) :
    (estimate p b s x).certain = some 0 ∧ (estimate p b s x).blocked = true := by
  simp [Estimate.certain,estimate,policy,sub,failed,Option.any]

theorem directIndependent (p : Rules) (b : Ledger.Book) (s : Surety.Report) (x : Surety.Position)
    {k : Surety.Contract} (policy : s.contract = some k) (direct : k.subsidiary = false)
    (room : b.creditedBy .surety ≠ k.limit) :
    (estimate p b s x).certain = x.maximum ∧ (estimate p b s x).blocked = false := by
  simp [Estimate.certain,estimate,policy,direct,Ne.symm room,Option.any]
  split <;> simp_all

theorem positiveCore {p : Rules} {b : Ledger.Book} {s : Surety.Report} {x : Surety.Position}
    {n : Money} (ok : (estimate p b s x).high = some n) (pos : 0 < n) :
    ∃ m, x.maximum = some m ∧ n ≤ m := by
  simp only [estimate] at ok
  split at ok
  · cases ok; exact False.elim ((Nat.lt_irrefl 0) pos)
  split at ok
  · exact ⟨n,ok,Nat.le_refl _⟩
  split at ok
  · contradiction
  next part _ =>
    cases hm : x.maximum with
    | none =>
      change restrictAmount x.maximum part.high = some n at ok
      rw [hm,restrictAmount] at ok
      split at ok
      · cases ok; exact False.elim ((Nat.lt_irrefl 0) pos)
      contradiction
    | some m =>
      change restrictAmount x.maximum part.high = some n at ok
      rw [hm,restrictKnown] at ok
      cases ok
      exact ⟨m,rfl,Nat.min_le_right _ _⟩

theorem positiveBreach {h : History} {p : Surety.Premises} {v : Surety.Frame} {who : Person}
    {c : Surety.Cover} {br : Option Bool} {n : Money} (pos : 0 < n)
    (yes : (Surety.position h p v who c br).maximum = some n) : br = some true := by
  simp only [Surety.position,Surety.access] at yes
  split at yes
  · cases yes; exact False.elim ((Nat.lt_irrefl 0) pos)
  split at yes
  · cases yes; exact False.elim ((Nat.lt_irrefl 0) pos)
  split at yes
  · cases yes; exact False.elim ((Nat.lt_irrefl 0) pos)
  next nf =>
    split at yes
    · contradiction
    next yes' =>
      cases br with
      | none => simp at yes'
      | some v => cases v <;> simp_all

theorem activeSince {day : Day} {r : Money} {who : Option Bool} {since : Option Day}
    (ok : breached day r who since = some true) :
    0 < r ∧ who = some true ∧ ∃ t, since = some t ∧ t ≤ day := by
  unfold breached at ok
  split at ok
  · contradiction
  next active =>
    split at ok
    · next liable =>
      cases since with
      | none => contradiction
      | some t =>
        simp at active ok liable
        exact ⟨Nat.pos_of_ne_zero active.1,liable,t,rfl,ok⟩
    contradiction


theorem positiveN {h : History} {p : Rules} {b : Ledger.Book} {last : Bool}
    {s : Surety.Report} (ok : Surety.evaluate h (facts h p b last) = .ok s)
    {n : Money} (cap : (estimate p b s s.incoming).high = some n) (pos : 0 < n) :
    0 < b.remaining ∧ (debt h p).incoming = some true ∧
    ∃ t, p.breachN = some t ∧ t ≤ h.asOf := by
  obtain ⟨m,hm,le⟩ := positiveCore cap pos
  obtain ⟨v,_,rfl⟩ := Surety.evaluated ok
  exact activeSince (positiveBreach (Nat.lt_of_lt_of_le pos le) hm)

theorem positiveD {h : History} {p : Rules} {b : Ledger.Book} {last : Bool}
    {s : Surety.Report} (ok : Surety.evaluate h (facts h p b last) = .ok s)
    {n : Money} (cap : (estimate p b s s.original).high = some n) (pos : 0 < n) :
    0 < b.remaining ∧ (debt h p).original = some true ∧ ordinaryD (debt h p) = true ∧
    ∃ t, p.breachD = some t ∧ t ≤ h.asOf := by
  obtain ⟨m,hm,le⟩ := positiveCore cap pos
  obtain ⟨v,_,rfl⟩ := Surety.evaluated ok
  have br : (facts h p b last).breachOriginal = some true :=
    positiveBreach (Nat.lt_of_lt_of_le pos le) hm
  simp only [facts] at br
  obtain ⟨rest,role,t,since,byDay⟩ := activeSince br
  split at since
  · exact ⟨rest,role,by assumption,t,since,byDay⟩
  contradiction

end Life.Model

namespace Life.Model

theorem whenAccepted {v : Estimate} {n : Money} (ok : v.within n = some true) :
    ∃ m, v.high = some m ∧ n ≤ m := by
  simp only [Estimate.within] at ok
  split at ok
  · next same =>
    have hp := ((beq_iff_eq _ _).mp same).symm.trans ok
    cases he : v.high with
    | none => simp [fitsAmount,he] at hp
    | some m => exact ⟨m,rfl,by simpa [fitsAmount,he] using hp⟩
  contradiction

theorem everyAllocation {p : Rules} {b : Ledger.Book} {s : Surety.Report}
    {x : Surety.Position} {k : Surety.Contract} (pol : s.contract = some k)
    (sub : k.subsidiary = true) (room : b.creditedBy .surety ≠ k.limit)
    (gate : (Surety.gate p.reading.filters x.response.ground x.remedies.bar).value ≠ some false)
    {u : Portion} (part : portion b s x.person = some u)
    {m n : Money} (cap : x.maximum = some m) {z : Bool}
    (yes : (estimate p b s x).within n = some z) :
    ∀ a, VScope.allocation u.prior u.asked u.credited a →
       decide (n ≤ min (u.asked-a) m) = z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,size,_,paid,low,high⟩ := portionSource part
  have le : u.credited ≤ u.prior := by rw [paid]; exact Nat.sub_le _ _
  have ends : (estimate p b s x).low = some (min u.low m) ∧
      (estimate p b s x).high = some (min u.high m) := by
    simp [estimate,pol,sub,Option.any,Ne.symm room,gate,part,cap,restrictKnown]
    by_cases eq : m = 0 <;> simp [eq]
  intro a allowed
  have bound := (allocationBounds size le m).1 a allowed
  apply fixedVerdict ends.1 ends.2 yes
  · rw [low]; exact bound.1
  · rw [high]; exact bound.2

theorem finalBound {i : Input} {a : Answer} (d : Derivation i a)
    {x : Surety.Position} (sideOf : x = a.security.original ∨ x = a.security.incoming)
    {n : Money} (cap : (estimate a.rules a.book a.security x).high = some n)
    (pos : 0 < n) :
    x.cover.value = some true ∧ n ≤ a.book.remaining ∧
    ∃ k, a.security.contract = some k ∧ n + a.spent ≤ k.limit := by
  obtain ⟨m,hm,le⟩ := positiveCore cap pos
  obtain ⟨c,rest,k,pol,limit⟩ := bounded d sideOf hm (Nat.lt_of_lt_of_le pos le)
  exact ⟨c,Nat.le_trans le rest,k,pol,Nat.le_trans (Nat.add_le_add_right le _) limit⟩

end Life.Model
