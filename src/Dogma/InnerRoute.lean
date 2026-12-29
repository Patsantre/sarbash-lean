import Dogma.InnerRouteFiling



set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.InnerRoute
open Inside

structure Decision where
  channel : Bool
  documents : Bool
  external : Bool
  amount : Nat
  deriving Repr, DecidableEq

def Decision.formal (d : Decision) := d.channel && d.documents
def Decision.project (d : Decision) := (d.formal, d.external, d.amount)



def evaluate (k : Key) (x : File) (v : Approach) : Option Decision :=
  if eligible k x then
    some ⟨route x, Call.paperwork (text x) (rule x) x.request,
      good x || approved v x, coverage x⟩
  else none

def Conforming (x : File) := Allowed x ∧ Annexes x

def Authorized (x : File) (t : Moment) (s : Source) (n : Nat) : Prop :=
  ∃ a ∈ x.grants, Covers (text x) x.paid .performance t s n a



theorem changeChannel (k : Key) (x : File) (ch) :
    let y := {x with request := {x.request with main := {x.request.main with channel := ch}}}
    (Scope k y ↔ Scope k x) ∧ (Annexes y ↔ Annexes x) ∧
    ∀ t s n, Authorized y t s n ↔ Authorized x t s n := by
  dsimp only
  rw [← eligible_iff,← eligible_iff]
  exact ⟨Iff.rfl,Iff.rfl,fun _ _ _ => Iff.rfl⟩


def Outside (x : File) (v : Approach) : Prop :=
  Conforming x ∨ match v with
  | .internal => False
  | .atPayment => Authorized x x.paid.time .approval x.paid.what.units
  | .both => Authorized x x.cut .approval x.paid.what.units



def Due (x : File) (n : Nat) : Prop :=
  n ≤ x.paid.what.units ∧
    ((Conforming x ∧ x.issuance.term ≠ .insurance) ∨
     (¬ Conforming x ∧ ∃ src, Authorized x x.cut src n))

def Follows (x : File) (v : Approach) (d : Decision) : Prop :=
  (d.channel = true ↔ Allowed x) ∧ (d.documents = true ↔ Annexes x) ∧
  (d.external = true ↔ Outside x v) ∧
  ∀ n : Nat, 0 < n → (n ≤ d.amount ↔ Due x n)

theorem authority_iff (x n) (p : 0 < n) :
    n ≤ part (text x) x.paid .performance x.cut .common x.grants ↔
    n ≤ x.paid.what.units ∧ ∃ src, Authorized x x.cut src n := by
  rw [part_iff _ _ _ _ _ _ _ p]
  apply and_congr_right
  intro _
  constructor
  · rintro (h|⟨_,h⟩)
    · exact ⟨.agreement,h⟩
    · exact ⟨.approval,h⟩
  · rintro ⟨s,h⟩
    cases s
    · exact .inl h
    · exact .inr ⟨.inl rfl,h⟩

theorem coverage_iff {k x} (s : Scope k x) (n) (p : 0 < n) :
    n ≤ coverage x ↔ Due x n := by
  have g : good x = true ↔ Conforming x := good_iff s
  by_cases ok : Conforming x
  · cases term : x.issuance.term <;>
      simp [coverage, g.mpr ok, Due, ok, term, credit] <;> omega
  · simpa [coverage, g, Due, ok] using authority_iff x n p

theorem outside_iff {k x} (s : Scope k x) (v) :
    (good x || approved v x) = true ↔ Outside x v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_⟩ := s.id
  cases v <;>
    simp [Outside, Conforming, good_iff s, approved, Authorized, permits_iff _ _ _ _ _ _ _ p]

private theorem bool_ext {a b : Bool} {P : Prop}
    (h : a = true ↔ P) (j : b = true ↔ P) : a = b := by
  have w := h.trans j.symm
  cases a <;> cases b <;> simp_all


theorem evaluate_iff (k x v d) :
    evaluate k x v = some d ↔ Scope k x ∧ Follows x v d := by
  constructor
  · intro h
    unfold evaluate at h
    split at h
    · rename_i ok
      have s := (eligible_iff ..).mp ok
      cases Option.some.inj h
      exact ⟨s,route_iff x,paperwork_iff s,outside_iff s v,coverage_iff s⟩
    · contradiction
  · rintro ⟨s,hc,hp,he,hn⟩
    have c := bool_ext (route_iff x) hc
    have f := bool_ext (paperwork_iff s) hp
    have e := bool_ext (outside_iff s v) he
    have a : coverage x = d.amount := by
      have z (n) (p : 0 < n) := (coverage_iff s n p).trans (hn n p).symm
      apply Nat.le_antisymm
      · by_cases p : 0 < coverage x
        · exact (z _ p).mp (Nat.le_refl _)
        · omega
      · by_cases p : 0 < d.amount
        · exact (z _ p).mpr (Nat.le_refl _)
        · omega
    rw [evaluate, if_pos ((eligible_iff ..).mpr s), c, f, e, a]

theorem none_iff (k x v) : evaluate k x v = none ↔ ¬ Scope k x := by
  simp [evaluate, ← eligible_iff]

theorem exists_iff (k x v) : (∃ d, evaluate k x v = some d) ↔ Scope k x := by
  constructor
  · rintro ⟨d,h⟩
    exact ((evaluate_iff ..).mp h).1
  · intro s
    exact ⟨_,by rw [evaluate,if_pos ((eligible_iff ..).mpr s)]⟩

theorem wrongDebt {k x} (bad : k ≠ (text x).secured) (v) :
    relates k x = false ∧ evaluate k x v = none := by
  rw [← Bool.not_eq_true, relates_iff, none_iff]
  exact ⟨fun h => bad h.1, fun h => bad h.id.1⟩

theorem bound {k x v d} (h : evaluate k x v = some d) :
    d.amount ≤ x.paid.what.units ∧ x.paid.what.units ≤ x.request.requested ∧
      x.request.requested ≤ x.face := by
  obtain ⟨s,_,_,_,a⟩ := (evaluate_iff ..).mp h
  refine ⟨?_,s.amount,s.limit⟩
  by_cases p : 0 < d.amount
  · exact ((a _ p).mp (Nat.le_refl _)).1
  · omega

theorem defect_iff {k x v d} (h : evaluate k x v = some d)
    (bad : ¬ Conforming x) (n) (p : 0 < n) :
    n ≤ d.amount ↔ n ≤ x.paid.what.units ∧ ∃ src, Authorized x x.cut src n := by
  obtain ⟨_,_,_,_,a⟩ := (evaluate_iff ..).mp h
  simpa [Due,bad] using a n p



theorem approval_iff {k x} (s : Scope k x) (bad : ¬ Conforming x)
    (v) (n) (p : 0 < n) (noPact : ¬ Authorized x x.cut .agreement n) :
    (∃ d, evaluate k x v = some d ∧ n ≤ d.amount) ↔
    n ≤ x.paid.what.units ∧ Authorized x x.cut .approval n := by
  constructor
  · rintro ⟨d,h,a⟩
    obtain ⟨b,src,u⟩ := (defect_iff h bad n p).mp a
    cases src
    · exact False.elim (noPact u)
    · exact ⟨b,u⟩
  · rintro ⟨b,u⟩
    obtain ⟨d,h⟩ := (exists_iff k x v).mpr s
    exact ⟨d,h,(defect_iff h bad n p).mpr ⟨b,.approval,u⟩⟩

theorem ordinary_iff (k x v n) :
    evaluate k x v = some ⟨true,true,true,n⟩ ↔ Scope k x ∧ Conforming x ∧
      ((x.issuance.term = .insurance ∧ n = 0) ∨
       (x.issuance.term ≠ .insurance ∧ n = x.paid.what.units)) := by
  have value (s : Scope k x) (a : Conforming x) :
      evaluate k x v = some ⟨true,true,true,n⟩ ↔
        ((x.issuance.term = .insurance ∧ n = 0) ∨
         (x.issuance.term ≠ .insurance ∧ n = x.paid.what.units)) := by
    cases term : x.issuance.term <;>
      simp [evaluate,(eligible_iff ..).mpr s,(route_iff _).mpr a.1,(paperwork_iff s).mpr a.2,
        coverage,(good_iff s).mpr a,credit,term,eq_comm (a:=n)]
  constructor
  · intro h
    obtain ⟨s,c,p,_⟩ := (evaluate_iff ..).mp h
    have a : Conforming x := ⟨c.mp rfl,p.mp rfl⟩
    exact ⟨s,a,(value s a).mp h⟩
  · exact fun ⟨s,a,b⟩ => (value s a).mpr b

theorem internal {k x d} (h : evaluate k x .internal = some d) :
    d.formal = d.external ∧ (d.external = true ↔ Conforming x) := by
  obtain ⟨_,c,p,e,_⟩ := (evaluate_iff ..).mp h
  have formal : d.formal = true ↔ Conforming x := by
    simp only [Decision.formal, Bool.and_eq_true, c, p, Conforming]
  have out : d.external = true ↔ Conforming x := by simpa [Outside] using e
  exact ⟨bool_ext formal out,out⟩

theorem readingInvariant {k x v w d e}
    (h : evaluate k x v = some d) (j : evaluate k x w = some e) :
    d.channel = e.channel ∧ d.documents = e.documents ∧ d.amount = e.amount := by
  have s := ((evaluate_iff ..).mp h).1
  rw [evaluate, if_pos ((eligible_iff ..).mpr s)] at h j
  cases Option.some.inj h
  cases Option.some.inj j
  exact ⟨rfl,rfl,rfl⟩

theorem fullApproval {k x} (s : Scope k x) (bad : ¬ Conforming x)
    (ok : Authorized x x.cut .approval x.paid.what.units) :
    ∃ d, evaluate k x .internal = some d ∧ d.external = false ∧ d.amount = x.paid.what.units := by
  cases h : evaluate k x .internal with
  | none => exact False.elim (((none_iff ..).mp h) s)
  | some d =>
    have p : 0 < x.paid.what.units := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,_⟩ := s.id
      exact u
    exact ⟨d,rfl,by rw [← Bool.not_eq_true,(internal h).2]; exact bad,
      Nat.le_antisymm (bound h).1 ((defect_iff h bad _ p).mpr ⟨Nat.le_refl _,.approval,ok⟩)⟩



theorem agrees {k x} (s : Scope k x) (ch : Allowed x)
    (old : good x = true ∨ Inside.missing x = true) (v) :
    (evaluate k x v).map Decision.project = Inside.report x v := by
  have g : (route x && Call.paperwork (text x) (rule x) x.request) = good x :=
    bool_ext (by rw [Bool.and_eq_true,route_iff,paperwork_iff s]) (good_iff s)
  have a : (good x || Inside.missing x) = true := Bool.or_eq_true .. |>.mpr old
  simp only [evaluate,(eligible_iff ..).mpr s,if_true,Option.map,Decision.project,
    Decision.formal,g,Inside.report,(actual_iff s).mpr ch,s.settled,a,Bool.true_and]

theorem oldGap {k x} (s : Scope k x) (bad : ¬ Allowed x) (v) (ps : List Permit) :
    Inside.report x v = none ∧
    approvedPayment v (text x) (rule x) x.request x.paid x.cut ps true x.face = (false,0) ∧
    evaluate k x v ≠ none := by
  have a : actual x = false := by rw [← Bool.not_eq_true,actual_iff s]; exact bad
  have l : linked (text x) (rule x) x.request x.paid x.cut = false := by
    rw [← Bool.not_eq_true,linked_iff s.id]
    exact fun h => bad h.2.2.1
  simp [Inside.report,a,approvedPayment,l,none_iff,s]

def withBusiness (k : Key) (x : File) (b : Business) (v : Approach) :=
  (facts x b,evaluate k x v)

theorem sameDebt {k x b v n d} (h : withBusiness k x b v = (some n,some d)) :
    b.pair.second.key = k ∧ Inside.terms x b = true ∧ Follows x v d := by
  obtain ⟨a,z⟩ := Prod.mk.inj h
  obtain ⟨s,r⟩ := (evaluate_iff ..).mp z
  exact ⟨(rightPeople a).2.2.1.trans s.id.1.symm,((earned ..).mp a).1,r⟩



def material (m : Pause.Maturity.File) (e : Item Ledger.Payment)
    (p : Cost.Pact) (gs : List Grant) (t : Moment) (closed : Evidence) : File :=
  ⟨m.copy,m.face,p,m.request,m.stamps,e,gs,t,closed⟩

def process (m : Pause.Maturity.File) (p : Cost.Pact) (gs : List Grant)
    (t : Moment) (closed : Evidence) (v : Approach) : Option Decision :=
  match m.paid with
  | [e] => evaluate m.linked (material m e p gs t closed) v
  | _ => none

theorem process_iff (m p gs t closed v d) :
    process m p gs t closed v = some d ↔
    ∃ e, m.paid = [e] ∧ Scope m.linked (material m e p gs t closed) ∧
      Follows (material m e p gs t closed) v d := by
  cases h : m.paid with
  | nil => simp [process,h]
  | cons e es =>
    cases es <;> simp [process,h,evaluate_iff]

theorem roundTrip (k x m v) :
    process (examine k x m) x.issuance x.grants x.cut x.complete v = evaluate k x v := rfl

theorem processDebt {m p gs t closed v d} (h : process m p gs t closed v = some d) :
    m.linked = m.copy.sent.text.secured := by
  obtain ⟨_,_,s,_⟩ := (process_iff ..).mp h
  exact s.id.1



theorem processReasons {m p gs t closed v d} (h : process m p gs t closed v = some d)
    (r : Pause.Reason) :
    ((Pause.Scrutiny.reasons m).any (fun rs => decide (r ∈ rs)) = true) ↔
      match r with
      | .request => d.channel = false
      | .annex => d.documents = false
      | .late => False := by
  obtain ⟨e,paid,s,c,f,_⟩ := (process_iff ..).mp h
  have eq : examine m.linked (material m e p gs t closed) m = m := by
    unfold examine material
    rw [← paid]
  have a := diagnosis s m r
  rw [eq] at a
  cases r <;> simpa only [← c,← f,Bool.not_eq_true] using a

end Dogma.Guarantee.Recourse.InnerRoute
