import Dogma.InboxAllowance
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Only
open Life Life.Ledger Mixed Revision Integrated Common
open ReturnToDebtor (claim arose)



structure OnRecord where
  history : Result
  parts : List Finding
  jointly : Bool
  deriving Repr, DecidableEq

def check (v t) (ps : List Part) := OnRecord.mk t (ps.map (ask v t)) (together v t ps)

structure Assessment where
  records : List OnRecord
  answer : Dogma.Evidence
  deriving Repr, DecidableEq

def assessAll (v ps) (ts : List Result) :=
  Assessment.mk (ts.map fun t => check v t ps)
    (Evidence.conclude ts fun t => together v t ps)

def explainAll (i s q v ps) :=
  let r := review i s q
  (r.1, r.2.map fun p => (p.1,p.2.map (assessAll v ps)))

theorem inspect_iff (i s q v ps u a) :
    (explainAll i s q v ps).2=.ok (u,.ok a) ↔
      ∃ ts, (review i s q).2=.ok (u,.ok ts) ∧ a=assessAll v ps ts := by
  cases h : (review i s q).2 with
  | error => simp [explainAll,h,Except.map]
  | ok r =>
    obtain ⟨w,z⟩ := r
    cases z <;> simp [explainAll,h,Except.map,eq_comm,and_assoc]

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {v : Rule} {ps : List Part} {a : Assessment}

theorem possibility (h : (explainAll i s q v ps).2=.ok (u,.ok a)) (b : Bool) :
    a.answer.allows b=true ↔
    ∃ t, (∃ ts, (review i s q).2=.ok (u,.ok ts) ∧ t ∈ ts) ∧
      (Permitted q t ps ↔ b=true) := by
  obtain ⟨ts,p,rfl⟩ := (inspect_iff ..).mp h
  unfold assessAll
  rw [Evidence.conclude_iff]
  constructor
  · rintro ⟨t,m,n⟩
    exact ⟨t,⟨ts,p,m⟩,((together_iff p m v ps).symm.trans (Bool.eq_iff_iff.mp n))⟩
  · rintro ⟨t,⟨rs,g,m⟩,e⟩
    have eq := Except.ok.inj (Prod.mk.inj (Except.ok.inj (p.symm.trans g))).2
    subst rs
    exact ⟨t,m,Bool.eq_iff_iff.mpr ((together_iff p m v ps).trans e)⟩

theorem oneHistory (h : (explainAll i s q v ps).2=.ok (u,.ok a)) :
    a.answer.allows true=true ↔ ∃ z ys b k, Accepted i s q z u ys b k ∧
      Permitted q (display s q ys b k) ps := by
  rw [possibility h]
  constructor
  · rintro ⟨t,j,e⟩
    obtain ⟨z,ys,b,k,m,rfl⟩ := (graph ..).mp j
    exact ⟨z,ys,b,k,m,e.mpr rfl⟩
  · rintro ⟨z,ys,b,k,m,e⟩
    exact ⟨_,(graph ..).mpr ⟨z,ys,b,k,m,rfl⟩,by simp [e]⟩

theorem reading (h : (explainAll i s q v ps).2=.ok (u,.ok a)) {j}
    (k : j ∈ a.records) :
    j.parts=ps.map (ask v j.history) ∧
    (j.jointly=true ↔ Permitted q j.history ps) ∧
    ∀ p ∈ ps, j.jointly=true →
      ∃ x, Unique j.history p.origin x ∧ x.direct=0 ∧
        x.event.regained+total p.origin ps≤x.expense ∧
        x.debtor=p.fromDebtor ∧ x.creditor=p.against := by
  obtain ⟨ts,e,rfl⟩ := (inspect_iff ..).mp h
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp k
  exact ⟨rfl,together_iff e m v ps,fun _ p f => noDouble e m f p⟩

theorem oneMeaning (i s q ps u a b)
    (x : (explainAll i s q .object ps).2=.ok (u,.ok a))
    (y : (explainAll i s q .exclusive ps).2=.ok (u,.ok b)) :
    a.answer=b.answer := by
  have z (u : Bool) := (possibility x u).trans (possibility y u).symm
  have f := z false
  have t := z true
  cases ea : a.answer <;> cases eb : b.answer <;> simp [ea,eb,Evidence.allows] at f t ⊢

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Only
