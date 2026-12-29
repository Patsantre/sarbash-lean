import Dogma.PauseNoticeStart
import Dogma.PauseIndexed




set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Notice

def finish (x : Input) (v : EndView) := cutoff v (log x).span
def expired (x : Input) := (Desk.doc x.desk).last < x.desk.cut.day
instance (x : Input) : Decidable (expired x) := inferInstanceAs
  (Decidable ((Desk.doc x.desk).last < x.desk.cut.day))

def state (x : Input) (v : EndView) (w : Effect) (n : Nat) : Result :=
  if w = .extinguished ∧ expired x then .ceased
  else if n = 0 then .paid
  else if x.desk.cut.earlier (finish x v) then .wait else .pay n

def answer (x : Input) (v : EndView) (w : Effect) : Option (Nat × Result) :=
  if recorded x && (permission x).isSome then
    (balance x.desk x.desk.cut).map fun n => (n,state x v w n)
  else none

def Account (x : Input) (n : Nat) :=
  Recorded x ∧ (∃ a, Permitted x a) ∧ Books x.desk x.desk.cut ∧
    n + total x.desk x.desk.cut = x.desk.file.request.requested

def Continues (x : Input) (w : Effect) :=
  w = .submitted ∨ x.desk.cut.day ≤ (Desk.doc x.desk).last

def Consequence (x : Input) (v : EndView) (w : Effect) (n : Nat) : Result → Prop
  | .ceased => w = .extinguished ∧ expired x
  | .paid => Continues x w ∧ n = 0
  | .wait => Continues x w ∧ 0 < n ∧ x.desk.cut.earlier (finish x v) = true
  | .pay k => Continues x w ∧ 0 < n ∧ x.desk.cut.earlier (finish x v) = false ∧ k = n
  | .refused | .missed => False

theorem state_iff (x v w n r) : state x v w n = r ↔ Consequence x v w n r := by
  have ne : ¬ (w = .extinguished ∧ expired x) ↔ Continues x w := by
    cases w <;> simp [Continues,expired,Nat.not_lt]
  by_cases e : w = .extinguished ∧ expired x
  · have k : ¬ Continues x w := fun h => ne.mpr h e
    rw [e.1] at k
    cases r <;> simp [state,Consequence,e,k]
  have k := ne.mp e
  cases r <;> cases h : x.desk.cut.earlier (finish x v) <;>
    cases n <;> simp [state,Consequence,e,k,h,eq_comm]



theorem answer_iff (x v w n r) : answer x v w = some (n,r) ↔
    Account x n ∧ Consequence x v w n r := by
  have existsPerm : (permission x).isSome = true ↔ ∃ a, Permitted x a := by
    simp only [← permission_iff]
    cases permission x <;> simp
  have k : (balance x.desk x.desk.cut).map (fun n => (n,state x v w n)) = some (n,r) ↔
      balance x.desk x.desk.cut = some n ∧ state x v w n = r := by
    cases balance x.desk x.desk.cut <;> simp
    rintro rfl
    rfl
  unfold answer
  split
  · rename_i h
    rw [Bool.and_eq_true,recorded_iff,existsPerm] at h
    simp only [k,balance_iff,state_iff,Account,h.1,h.2,true_and]
  · rename_i h
    rw [Bool.and_eq_true,recorded_iff,existsPerm] at h
    exact iff_of_false (by simp) (fun p => h ⟨p.1.1,p.1.2.1⟩)

theorem pay_iff (x v w n k) : answer x v w = some (n,.pay k) ↔
    Recorded x ∧ (∃ a, Permitted x a) ∧ Books x.desk x.desk.cut ∧
    k + total x.desk x.desk.cut = x.desk.file.request.requested ∧
    (w = .submitted ∨ x.desk.cut.day ≤ (Desk.doc x.desk).last) ∧ 0 < k ∧
    x.desk.cut.earlier (finish x v) = false ∧ n = k := by
  rw [answer_iff,Consequence]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,l,p,t,rfl⟩
    exact ⟨a,b,c,d,l,p,t,rfl⟩
  · rintro ⟨a,b,c,d,l,p,t,rfl⟩
    exact ⟨⟨a,b,c,d⟩,l,p,t,rfl⟩

theorem lapse_iff (x v w n) : answer x v w = some (n,.ceased) ↔
    Account x n ∧ w = .extinguished ∧ (Desk.doc x.desk).last < x.desk.cut.day :=
  answer_iff ..

theorem bothReadings {x v n} (a : Account x n) (p : 0 < n)
    (e : x.desk.cut.earlier (finish x v) = false) :
    answer x v .submitted = some (n,.pay n) ∧
    (answer x v .extinguished = some (n,.pay n) ↔ x.desk.cut.day ≤ (Desk.doc x.desk).last) ∧
    (answer x v .extinguished = some (n,.ceased) ↔ (Desk.doc x.desk).last < x.desk.cut.day) := by
  simp [answer_iff,Consequence,Continues,expired,a,e,p]

theorem sameJournal {x v w n r v' w' n' r'} (a : answer x v w = some (n,r))
    (b : answer x v' w' = some (n',r')) : n = n' := by
  have h := ((answer_iff ..).mp a).1.2.2.2
  have k := ((answer_iff ..).mp b).1.2.2.2
  omega

theorem necessary {x v w n r} (h : answer x v w = some (n,r)) :
    Within x.desk x.source ∧ (∀ u, Desk.answer x.desk u = some true) ∧
    Standstill.happened (log x) = true ∧ Docket.justified (inquiry x) = .yes ∧
    Trace.Admissible (journal x.desk x.desk.cut) := by
  obtain ⟨⟨rec,⟨_,p⟩,b,_⟩,_⟩ := (answer_iff ..).mp h
  exact ⟨p.1,(Desk.clear_iff _).mp ((clear_iff _).mpr p.1.1),rec.1,
    supported p.2.2.2.2.1,b.2.1⟩

theorem unresolved {x p} (m : p ∈ Desk.packets x.desk) (gap : Desk.timed x.desk p = none)
    (v w) : answer x v w = none := by
  cases h : answer x v w with
  | none => rfl
  | some z =>
    obtain ⟨n,r⟩ := z
    have yes := (admissible_iff ..).mpr (necessary h).1
    rw [noConfirmation x.desk x.source p m gap] at yes
    contradiction

theorem stop {x u} (h : Desk.answer x.desk u ≠ some true) (v w) : answer x v w = none := by
  cases a : answer x v w with
  | none => rfl
  | some z => obtain ⟨_,_⟩ := z; exact False.elim (h ((necessary a).2.1 u))




theorem agrees {x v w n r} (h : answer x v w = some (n,r))
    (one : x.desk.file.request.additions = [])
    (old : Indexed.started x.desk.file x.desk.cut = true)
    (dates : Maturity.live x.desk.file x.desk.cut = false ↔ expired x) :
    Indexed.answer x.desk.file v w x.desk.cut = some (n,r) := by
  have full : collected x.desk = x.desk.file := by
    have f : Desk.extra x.desk = [] := by
      cases e : (Desk.policy x.desk).supplements <;>
        simp [Desk.extra,e,Desk.following,Review.Parcel.part,Desk.base,Desk.request,one]
    have a : Desk.combined x.desk = x.desk.file.request := by
      simp [Desk.combined,Desk.papers,Desk.packets,f,List.bind,Desk.main,Desk.request]
      rw [← one]
    simp [collected,a]
  obtain ⟨⟨_,_,b,q⟩,c⟩ := (answer_iff ..).mp h
  have k := (balance_iff ..).mpr ⟨b,q⟩
  rw [balance,if_pos ((ordered_iff ..).mpr b.2.2),full] at k
  obtain ⟨z,p,rfl⟩ := Option.map_eq_some'.mp k
  have l := (state_iff ..).mpr c
  rw [Indexed.answer,if_pos old,p]
  simp only [Option.map,Option.some.injEq,Prod.mk.injEq,true_and]
  unfold Maturity.decideCase
  simp only [dates]
  exact l



theorem deadlines {x v w n r} (h : answer x v w = some (n,r)) :
    Certificate.Verified (Desk.paper x.desk) (Desk.doc x.desk).parties.guarantor
      x.desk.file.copy.signed .yes ∧
    (Desk.paper x.desk).text.validity =
      some ⟨.dispatch,.dated (Desk.doc x.desk).last⟩ ∧
    Basis x.desk x.source ∧ ∃ b, Desk.bound x.desk = some b ∧
      x.desk.file.start.through b = true ∧ b.pos = x.desk.close ∧
      nominal x.desk ≤ b.day ∧ b.day ∉ x.desk.calendar.closedDays ∧
      ∀ j, nominal x.desk ≤ j → j < b.day → j ∈ x.desk.calendar.closedDays := by
  obtain ⟨c,i,_,_,s,p,q,m,t⟩ := (necessary h).1
  have day : x.desk.file.copy.laterDay = none := by
    have e := c.1
    simp only [Desk.entry,Bool.and_eq_true,Option.isNone_iff_eq_none,and_assoc] at e
    exact e.1
  let b : Moment := ⟨x.desk.calendar.lastDay (nominal x.desk),x.desk.close⟩
  have k := (limit_iff x.desk b).mpr ⟨p,q,m,rfl⟩
  obtain ⟨lo,op,pos,all⟩ := Desk.fromText _ _ k
  refine ⟨i.2.1,?_,s,b,k,t,pos,lo,op,all⟩
  simp only [Desk.paper,Reliance.copy,day]
  rfl

theorem none_iff (x v w) : answer x v w = none ↔
    ¬ (Recorded x ∧ (∃ a, Permitted x a) ∧ Books x.desk x.desk.cut) := by
  constructor
  · rintro h ⟨r,a,b⟩
    have hi := (bounds b).1
    let n := x.desk.file.request.requested - total x.desk x.desk.cut
    have c : Account x n := ⟨r,a,b,Nat.sub_add_cancel hi⟩
    have u := (answer_iff x v w n (state x v w n)).mpr ⟨c,(state_iff ..).mp rfl⟩
    rw [h] at u
    contradiction
  · intro no
    cases e : answer x v w with
    | none => rfl
    | some z =>
      obtain ⟨_,_⟩ := z
      obtain ⟨⟨r,a,b,_⟩,_⟩ := (answer_iff ..).mp e
      exact False.elim (no ⟨r,a,b⟩)

def append (x : Input) (es : Ledger.History) :=
  {x with desk := {x.desk with file := {x.desk.file with paid := x.desk.file.paid ++ es}}}

theorem unchanged {x es t} (h : ∀ e ∈ es, x.desk.cut.earlier e.time = true)
    (k : Moment.through t x.desk.cut = true) :
    journal (append x es).desk t = journal x.desk t := by
  have f : es.filter (fun e => e.time.through t) = [] := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have a := h e (.head _)
      have no : e.time.through t = false := by
        rw [← Bool.not_eq_true]
        simp only [Moment.before_iff,Moment.through_iff] at a k ⊢
        omega
      simp only [List.filter,no,Bool.false_eq_true,if_false,ih (fun q m => h q (.tail _ m))]
  change (x.desk.file.paid ++ es).filter (fun e => e.time.through t) = _
  unfold journal
  induction x.desk.file.paid with
  | nil => exact f
  | cons e ys ih => cases d : e.time.through t <;> simp [List.filter,d,ih]



theorem future {x es} (h : ∀ e ∈ es, x.desk.cut.earlier e.time = true)
    (k : x.desk.file.start.through x.desk.cut = true) (v w) :
    permission (append x es) = permission x ∧ answer (append x es) v w = answer x v w := by
  have atCut := unchanged h (show x.desk.cut.through x.desk.cut = true by simp [Moment.through_iff])
  have atStart := unchanged h k
  have eq (t) (p : journal (append x es).desk t = journal x.desk t) :
      balance (append x es).desk t = balance x.desk t := by
    have g (y : Desk.Case) : Maturity.close (collected y) t =
        Register.discharge (Desk.doc y) (Desk.policy y) y.file.face (Desk.combined y) [] t
          (journal y t) := rfl
    simp only [balance,ordered,g,p]
    rfl
  have l : Docket.ledger (inquiry (append x es)) = Docket.ledger (inquiry x) := atStart
  have a : Docket.pending (inquiry (append x es)) = Docket.pending (inquiry x) := by
    simp only [Docket.pending,l]
    rfl
  have t : (append x es).desk.file.start = x.desk.file.start := rfl
  have u : (append x es).desk.cut = x.desk.cut := rfl
  have b : permission (append x es) = permission x := by
    simp only [permission,t,a,eq _ atStart]
    rfl
  refine ⟨b,?_⟩
  simp only [answer,recorded,b,u,atCut,eq _ atCut]
  rfl

end Dogma.Guarantee.Pause.Notice
