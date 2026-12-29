import Dogma.CeilingReplyBounds



set_option autoImplicit false
namespace Dogma.Guarantee.Ceiling.Reply.Transfers

abbrev Event := Item Ledger.Payment

def total : List Event → Nat
  | [] => 0
  | e :: es => e.what.units + total es

def posted (f : Input) (d : Terms) (q : Collection) (t : Moment) (e : Event) :=
  (collected f d {q with transfer:=e} t).isSome

def account (f : Input) (d : Terms) (q : Collection) (t : Moment) (more : List Event) :=
  let all := q.transfer :: more
  if Trace.ordered all && all.all (posted f d q t) && decide (total all ≤ q.ordered)
    then some (q.ordered,total all,q.ordered-total all)
    else none

theorem posted_iff (f d q t e) : posted f d q t e = true ↔
    collected f d {q with transfer:=e} t = some (q.ordered,e.what.units) := by
  simp only [posted]
  cases h : collected f d {q with transfer:=e} t with
  | none => simp
  | some z =>
    obtain ⟨a,b⟩ := z
    obtain ⟨_,_,_,_,_,_,_,rfl,rfl⟩ := (collected_iff ..).mp h
    exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem account_iff (f d q t es a n m) :
    account f d q t es = some (a,n,m) ↔
    Trace.Admissible (q.transfer::es) ∧
    (∀ e ∈ q.transfer::es, collected f d {q with transfer:=e} t=some (q.ordered,e.what.units)) ∧
    q.ordered=a ∧ total (q.transfer::es)=n ∧ n+m=a := by
  simp only [account]
  split <;> rename_i h <;> simp only [Bool.and_eq_true,Trace.ordered_iff,List.all_eq_true,posted_iff,decide_eq_true_eq] at h
  · obtain ⟨⟨s,g⟩,j⟩ := h
    simp only [Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨s,g,rfl,rfl,by omega⟩
    · rintro ⟨_,_,rfl,rfl,k⟩
      exact ⟨rfl,rfl,by omega⟩
  · refine ⟨fun j => by contradiction,fun ⟨s,g,_u,_v,_w⟩ => (h ⟨⟨s,g⟩,by omega⟩).elim⟩

theorem limit (f d q t es a n m) (h : account f d q t es = some (a,n,m)) :
    0 < n ∧ n+m=a ∧
    ∃ z i j cap, (run f d).consequence=some (z,some (i,j,some cap)) ∧ a ≤ cap := by
  obtain ⟨_,g,rfl,rfl,e⟩ := (account_iff ..).mp h
  obtain ⟨p,_,k⟩ := collected_le _ _ _ _ _ _ (g q.transfer (List.mem_cons_self ..))
  exact ⟨by rw [total]; omega,e,k⟩

theorem distinct (f d q t es a n m) (h : account f d q t es = some (a,n,m)) :
    (∀ e ∈ es, q.transfer.uid ≠ e.uid) ∧
    (∀ e ∈ q.transfer :: es, ∀ p ∈ f.x.paid, p.uid ≠ e.uid) := by
  obtain ⟨r,g,_⟩ := (account_iff ..).mp h
  constructor
  · cases r with | cons _ _ _ k => exact fun e i => (k e i).1
  · intro e i p j
    obtain ⟨_,_,_,_,_,_,w,_⟩ := (collected_iff ..).mp (g e i)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,b⟩ := w
    exact (bne_iff_ne ..).mp ((List.all_eq_true ..).mp b p j)

theorem one (f d q t a n) :
    account f d q t [] = some (a,n,a-n) ↔ collected f d q t = some (a,n) := by
  rw [account_iff]
  constructor
  · rintro ⟨_,g,rfl,rfl,_⟩
    simpa [total] using g q.transfer (List.mem_cons_self ..)
  · intro h
    obtain ⟨_,_,_,_,_,_,_,rfl,rfl⟩ := (collected_iff ..).mp h
    have j := (collected_le _ _ _ _ _ _ h).2.1
    refine ⟨.cons _ _ .nil (by simp),?_,rfl,by simp [total],by omega⟩
    intro e i
    simp at i
    subst e
    exact h
end Dogma.Guarantee.Ceiling.Reply.Transfers
