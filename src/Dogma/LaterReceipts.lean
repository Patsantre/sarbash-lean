import Dogma.LaterBalance




set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts

inductive Flow (f : File) : List (Item Delivery) → List Entry → List Report → Prop where
  | nil (xs) : Flow f xs [] []
  | cons {xs e es r rs} :
    ReadAt f xs e r → Fresh r rs → Flow f (xs ++ [e.paid]) es rs →
    Flow f xs (e::es) (r::rs)

def scan (f : File) (xs : List (Item Delivery)) : List Entry → Option (List Report)
  | [] => some []
  | e::es => do
    let r ← one f xs e
    let rr ← scan f (xs ++ [e.paid]) es
    if fresh r rr then some (r::rr) else none

theorem scan_iff (f xs es rs) : scan f xs es = some rs ↔ Flow f xs es rs := by
  constructor
  · induction es generalizing xs rs with
    | nil => simp [scan]; rintro rfl; exact .nil _
    | cons e es ih =>
      simp only [scan,bind,Option.bind_eq_some]
      rintro ⟨r,a,rr,g,k⟩
      split at k
      · next z =>
        cases k
        exact .cons ((one_iff ..).mp a) ((fresh_iff ..).mp z) ((ih _ _) g)
      · contradiction
  · intro h
    induction h with
    | nil => rfl
    | cons h p _ ih => simp [scan,(one_iff ..).mpr h,(fresh_iff ..).mpr p,ih]

theorem unused {f xs es rs} (h : Flow f xs es rs) : Unused rs := by
  induction h with
  | nil => exact True.intro
  | cons _ p _ ih => exact ⟨p,ih⟩


def Early (f : File) : List Entry → Prop
  | [] => True
  | e::es =>
    (∀ t, (visible f.cut e).map (fun a => a.address.whenAt) = some t →
      ∀ x ∈ es, t.earlier x.paid.time = true) ∧ Early f es

theorem course_iff (f xs es rs) :
    Course f xs es rs ↔ Flow f xs es rs ∧ Early f es := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨.nil _,True.intro⟩
    | cons a t g _ ih =>
      refine ⟨.cons a g ih.1,?_,ih.2⟩
      unfold TimelyReply at t
      rw [←a.2.2.2] at t
      exact t
  · rintro ⟨h,w⟩
    induction h with
    | nil => exact .nil _
    | cons a g _ ih =>
      refine .cons a ?_ g (ih w.2)
      unfold TimelyReply
      rw [←a.2.2.2]
      exact w.1

theorem early_same (f es) (w : Early f es) : scan f [] es = run f [] es := by
  have equiv (rs) : scan f [] es = some rs ↔ run f [] es = some rs := by
    simp [run_iff,scan_iff,course_iff,w]
  cases a : scan f [] es with
  | some r => exact ((equiv _).mp a).symm
  | none =>
    cases b : run f [] es with
    | none => rfl
    | some r => have k := (equiv _).mpr b; rw [a] at k; contradiction

def total : List Entry → Nat
  | [] => 0
  | e::es => e.paid.what.units + total es



theorem counted {f xs es rs b} (h : Flow f xs es rs)
    (base : atIssue f.part f.deal f.cut = some b) :
    volume b f.cut (xs ++ es.map Entry.paid) = volume b f.cut xs + total es ∧
    (volume b f.cut xs ≤ b.units →
      volume b f.cut xs + total es ≤ b.units) := by
  induction h with
  | nil => simp [total]
  | @cons xs e es r _rs a _ _ ih =>
    have k := a.1
    have eq := Option.some.inj (((origin_iff ..).mpr k.1).symm.trans base)
    have ok := k.2.1.2 e.paid (includesLast (history f xs e))
    have step := volume_last b f.cut xs e.paid (eq ▸ ok.1) ok.2.1
    have bound := k.2.2.2.1
    obtain ⟨n,v,bal⟩ := k.2.2.1
    have z := reduced _ _ _ ((inspect_iff ..).mpr k)
    have same : volume b f.cut xs = n := by rw [←eq]; exact (Dogma.received_iff ..).mpr v
    have sum : r.duty.state.prior.credited + r.duty.state.prior.openAmount = b.units :=
      eq ▸ bal.1
    have paid : r.duty.state.prior.credited + r.duty.state.prior.extra = n := bal.2.1
    change e.paid.what.units ≤ r.duty.state.prior.openAmount at bound
    have small : volume b f.cut (xs ++ [e.paid]) ≤ b.units := by omega
    rw [List.map_cons,←List.singleton_append,←List.append_assoc,total]
    exact ⟨by rw [ih.1,step,Nat.add_assoc],fun _ => by have := ih.2 small; omega⟩

theorem timeline {f xs es rs} (h : Flow f xs es rs)
    (pre : Trace.Admissible (f.deal.issue::xs)) :
    Trace.Admissible (f.deal.issue::(xs ++ es.map Entry.paid)) := by
  induction h with
  | nil => simpa using pre
  | @cons xs e es _ _ a _ _ ih =>
    simpa only [List.map_cons,List.append_assoc,List.singleton_append] using ih a.1.2.1.1

theorem row {f xs es rs e r} (h : Flow f xs es rs) (m : (e,r) ∈ es.zip rs) :
    e ∈ es ∧ r ∈ rs ∧ ∃ ys, ReadAt f ys e r := by
  induction h with
  | nil => cases m
  | cons a _ _ ih =>
    rcases List.mem_cons.mp m with k|k
    · cases k; exact ⟨.head _,.head _,_,a⟩
    · obtain ⟨i,j,v⟩ := ih k
      exact ⟨.tail _ i,.tail _ j,v⟩

theorem paired {f xs es rs e} (h : Flow f xs es rs) (m : e ∈ es) :
    ∃ r, (e,r) ∈ es.zip rs := by
  induction h with
  | nil => cases m
  | cons _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨_,.head _⟩
    · obtain ⟨r,t⟩ := ih k; exact ⟨r,.tail _ t⟩

structure Book where
  base : Bond
  reports : List Report
  deriving DecidableEq, Repr

def collect (f : File) (es : List Entry) : Option Book := do
  let b ← atIssue f.part f.deal f.cut
  let rs ← scan f [] es
  if Many.distinct (Active.paperIDs rs) then some ⟨b,rs⟩ else none

def Recorded (f : File) (es : List Entry) (x : Book) :=
  Origin f.part f.deal f.cut x.base ∧ Flow f [] es x.reports ∧
    Many.Distinct (Active.paperIDs x.reports)

theorem collect_iff (f es x) : collect f es = some x ↔ Recorded f es x := by
  simp only [collect,Recorded,bind,Option.bind_eq_some,←origin_iff,←scan_iff,←Many.distinct_iff]
  constructor
  · rintro ⟨b,k,rs,h,g⟩
    split at g
    · next p => cases g; exact ⟨k,h,p⟩
    · contradiction
  · rintro ⟨k,h,p⟩
    exact ⟨_,k,_,h,by rw [if_pos p]⟩

theorem conservation {f es x} (ok : Recorded f es x) :
    Received x.base f.cut (es.map Entry.paid) (total es) ∧
    total es + (balance x.base f.cut (es.map Entry.paid)).openAmount = x.base.units := by
  have a := counted ok.2.1 ((origin_iff ..).mpr ok.1)
  simp only [List.nil_append,volume,Nat.zero_add,Nat.zero_le,true_implies] at a
  exact ⟨(Dogma.received_iff ..).mp a.1,by simp only [balance,settle,a.1]; omega⟩

theorem unique_payment {f es x} (ok : Recorded f es x) {a b : Entry}
    (i : a ∈ es) (j : b ∈ es) (k : a.paid.uid = b.paid.uid) : a.paid = b.paid := by
  have t := timeline ok.2.1 (.cons _ _ .nil (by simp))
  exact Trace.unique_id t (.tail _ (List.mem_map.mpr ⟨a,i,rfl⟩))
    (.tail _ (List.mem_map.mpr ⟨b,j,rfl⟩)) k

theorem repeated_original {f es x} (ok : Recorded f es x) (pre r rr k)
    (atRow : x.reports = pre ++ r::rr) (back : r.delivered = some k) :
    ∀ z ∈ rr, z.mentioned ≠ some k ∧ z.handed ≠ some k ∧
      z.delivered ≠ some k ∧ z.claimed ≠ some k := by
  have u := unused ok.2.1
  rw [atRow] at u
  clear atRow
  induction pre with
  | nil => exact u.1 k (.inl back)
  | cons _ _ ih => exact ih u.2

end Dogma.Bilateral.History.Papers.LaterReceipts
