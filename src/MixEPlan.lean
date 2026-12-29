import MixEState
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger



abbrev Allows := EventId → Path → Prop
abbrev Plan := EventId → Pool → Option Path

def Candidate (p : Rules) (a : Allows) (b : Book) (i : EventId) (k : Pool) (q : Path) : Prop :=
  q.pool = k ∧ a i q ∧ ∃ y d m, Source p b i q y d m

def FitsPayments (a : Allows) (b : Book) : Prop :=
  ∀ i q, Paid b i q → a i q

def Respects (b : Book) (π : Plan) : Prop :=
  ∀ i q, Paid b i q → π i q.pool = some q



structure Consistent (p : Rules) (a : Allows) (b : Book) (π : Plan) : Prop where
  paid : Respects b π
  basis : ∀ i k q l, b.lookup i = some l → π i k = some q → Candidate p a b i k q
  complete : ∀ i k q, Candidate p a b i k q → ∃ r, π i k = some r

theorem payment_candidate {p : Rules} {a : Allows} {b : Book}
    (st : State p b) (fit : FitsPayments a b) {i : EventId} {q : Path}
    (paid : Paid b i q) : Candidate p a b i q.pool q := by
  obtain ⟨c,h⟩ := st.settled i q paid
  exact ⟨rfl,fit i q paid,_,_,_,((query_iff st.sound.balance).mp h).1⟩

theorem needed {p : Rules} {a : Allows} {b : Book} {π : Plan}
    (st : State p b) (valid : Consistent p a b π) : FitsPayments a b := by
  intro i q paid
  obtain ⟨_,r⟩ := st.settled i q paid
  obtain ⟨⟨l,hit,_⟩,_⟩ := (query_iff st.sound.balance).mp r
  exact (valid.basis i _ q l hit (valid.paid i q paid)).2.1

theorem alternative {p : Rules} {b : Book} (st : State p b)
    {i : EventId} {q : Path} {y d m : Nat}
    (src : Source p b i q y d m) (ag : Agrees b i q) :
    query p b i q = .ok ⟨i,q,y,d,m,b.reimbursed i q.pool⟩ := by
  refine (query_iff st.sound.balance).mpr ⟨src,ag,?_,rfl,rfl,rfl⟩
  by_cases h : Paid b i q
  · obtain ⟨c,r⟩ := st.settled i q h
    obtain ⟨src',_,le,_⟩ := (query_iff st.sound.balance).mp r
    rw [(source_unique st.sound.balance src src').2.2]
    exact le
  · have z := noPay (b := b) (i := i) (k := q.pool) (fun r paid eq => h (ag r paid eq ▸ paid))
    rw [z]; exact Nat.zero_le _

theorem consistent_iff {p : Rules} {a : Allows} {b : Book}
    (st : State p b) : (∃ π, Consistent p a b π) ↔ FitsPayments a b := by
  constructor
  · rintro ⟨π,h⟩; exact needed st h
  intro fit
  have localPlan (i : EventId) (k : Pool) :
      ∃ s : Option Path, (∀ q, Paid b i q → q.pool = k → s = some q) ∧
        (∀ q, s = some q → Candidate p a b i k q) ∧
        (∀ q, Candidate p a b i k q → ∃ r, s = some r) := by
    by_cases paid : ∃ r, Paid b i r ∧ r.pool = k
    · obtain ⟨r,h,rfl⟩ := paid
      refine ⟨some r,?_,?_,fun _ _ => ⟨r,rfl⟩⟩
      · intro q e same
        rw [exclusive st.sound st.settled e h same]
      · intro q eq
        cases Option.some.inj eq
        exact payment_candidate st fit h
    have no (q : Path) (h : Paid b i q) (eq : q.pool = k) : False := paid ⟨q,h,eq⟩
    by_cases src : ∃ r, Candidate p a b i k r
    · obtain ⟨r,h⟩ := src
      refine ⟨some r, fun q e eq => False.elim (no q e eq),?_,fun _ _ => ⟨r,rfl⟩⟩
      intro q eq
      cases Option.some.inj eq
      exact h
    exact ⟨none,fun q e eq => False.elim (no q e eq),fun _ eq => by contradiction,
      fun q e => False.elim (src ⟨q,e⟩)⟩
  exact ⟨fun i k => (localPlan i k).choose,fun i q h => (localPlan i _).choose_spec.1 q h rfl,
    fun i k q _ _ => (localPlan i k).choose_spec.2.1 q,
    fun i k => (localPlan i k).choose_spec.2.2⟩

theorem respect_agrees {b : Book} {π : Plan} (ok : Respects b π)
    {i : EventId} {q : Path} (picked : π i q.pool = some q) : Agrees b i q := by
  intro old h eq
  have sel := ok i old h
  rw [eq,picked] at sel
  exact (Option.some.inj sel).symm

theorem fixed {p : Rules} {a : Allows} {b : Book} {π : Plan}
    (st : State p b) (valid : Consistent p a b π)
    {i : EventId} {k : Pool} {q : Path} {l : Line} (hit : b.lookup i = some l)
    (picked : π i k = some q) :
    q.pool = k ∧ a i q ∧ ∃ c, query p b i q = .ok c ∧ Ledger.review b i (some q) = .ok c := by
  obtain ⟨rfl,ok,y,d,m,src⟩ := valid.basis i k q l hit picked
  have r := alternative st src (respect_agrees valid.paid picked)
  obtain ⟨⟨_,look,_,ex⟩,rest⟩ := (query_iff st.sound.balance).mp r
  exact ⟨rfl,ok,_,r,(ledger_iff st.sound.balance).mpr ⟨_,look,ex,rest⟩⟩

theorem restrict_plan {p : Rules} {a : Allows} {b v : Book} {π : Plan}
    (ext : Extends b v) (sb : State p b) (sv : State p v)
    (valid : Consistent p a v π) : Consistent p a b π := by
  refine ⟨fun i q h => valid.paid i q (keeps_paid ext h),?_,?_⟩
  · intro i k q l hit picked
    obtain ⟨mem,rfl⟩ := Compare.D.findSource hit
    obtain ⟨pool,ok,y,d,m,src⟩ := valid.basis _ k q l (uniqueLine sv.sound.once (keep ext mem)).1 picked
    exact ⟨pool,ok,y,d,m,(sameSource ext sb.sound.once sv.sound.once hit).mpr src⟩
  · rintro i k q ⟨pool,ok,y,d,m,src⟩
    exact valid.complete i k q ⟨pool,ok,y,d,m,source_up ext sb.sound.once sv.sound.once src⟩



theorem possible_iff {p : Rules} {a : Allows} {b : Book}
    (st : State p b) (fit : FitsPayments a b) (i : EventId) (k : Pool) (q : Path) (c : Claim) :
    (∃ π, Consistent p a b π ∧ π i k = some q ∧ query p b i q = .ok c) ↔
      q.pool = k ∧ a i q ∧ query p b i q = .ok c := by
  constructor
  · rintro ⟨π,v,pick,h⟩
    obtain ⟨⟨l,hit,_⟩,_⟩ := (query_iff st.sound.balance).mp h
    have f := v.basis i k q l hit pick
    exact ⟨f.1,f.2.1,h⟩
  rintro ⟨rfl,allowed,h⟩
  obtain ⟨src,ag,_⟩ := (query_iff st.sound.balance).mp h
  obtain ⟨π,v⟩ := (consistent_iff st).mpr fit
  let out : Plan := fun j m => if (j,m) = (i,q.pool) then some q else π j m
  refine ⟨out,⟨?_,?_,?_⟩,by simp [out],h⟩
  · intro j r paid
    dsimp only [out]
    split
    · rename_i eq
      obtain ⟨rfl,same⟩ := Prod.mk.inj eq
      rw [ag _ paid same]
    exact v.paid j r paid
  · intro j k r l hit sel
    dsimp only [out] at sel
    split at sel
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      cases Option.some.inj sel
      exact ⟨rfl,allowed,_,_,_,src⟩
    exact v.basis j k r l hit sel
  · intro j k r hr
    dsimp only [out]
    split
    · exact ⟨q,rfl⟩
    exact v.complete j k r hr

theorem determined {p : Rules} {a : Allows} {b : Book} {π : Plan} (valid : Consistent p a b π)
    {i : EventId} {k : Pool} {q r : Path} {c d : Claim}
    (hq : π i k = some q) (hr : π i k = some r)
    (x : query p b i q = .ok c) (y : query p b i r = .ok d) :
    q = r ∧ c = d ∧ (Paid b i q → π i q.pool = some q) := by
  cases Option.some.inj (hq.symm.trans hr)
  exact ⟨rfl,Except.ok.inj (x.symm.trans y),valid.paid _ _⟩

end Mixed.E
