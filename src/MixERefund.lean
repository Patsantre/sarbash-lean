import MixEExtend
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger

theorem evidence {p : Rules} {b : Book} (st : State p b)
    {i : EventId} {q : Path} {c : Claim} (h : query p b i q = .ok c) :
    ∃ l w, b.lookup i = some l ∧ l.event.id = i ∧ Funded p b.terms l ∧
      attribution l = some (c.holder,w) ∧ l.bearer = some c.holder ∧
      Background p b l q ∧ Amount b.terms l q c.holder w c.debtor c.limit ∧
      0 < value l q.pool ∧ c.limit ≤ value l q.pool ∧
      c.source = i ∧ c.path = q ∧ c.recovered = b.reimbursed i q.pool ∧
      c.due + c.recovered = c.limit := by
  obtain ⟨⟨l,hit,bg,ex⟩,_,le,hi,hq,hr⟩ := (query_iff st.sound.balance).mp h
  have bound := expense_le ex
  obtain ⟨bearer,pos,x,w,attr,_,amount⟩ := ex
  obtain ⟨mem,same⟩ := Compare.D.findSource hit
  have receipt : 0 < l.received := by
    rw [← (line_bounds l).2.1]
    cases pk : q.pool <;> simp only [pk,value,Money] at pos ⊢ <;> omega
  have cash := st.origin l mem receipt
  have payer : x = c.holder := by
    rcases cash with ⟨z,u,n,r,s,ev,f,_⟩|⟨z,n,u,s,ev,f,_⟩ <;>
      simp [Line.bearer,f,attribution,ev] at bearer attr <;> exact attr.1.symm.trans bearer
  subst x
  exact ⟨l,w,hit,same,cash,attr,bearer,bg,amount,pos,bound,hi,hq,hr,
    Nat.sub_add_cancel (by rw [hr]; exact le)⟩

theorem refund_calc {p : Rules} {b : Book} (st : State p b)
    {i : EventId} {l : Line} (hit : b.lookup i = some l) (pos : 0 < l.excess) :
    ∃ x w n, l.event.fact = .paid x b.terms.creditor w n ∧ l.bearer = some x ∧
      l.prior < n ∧ l.excess = n - l.prior ∧
      query p b i .refund = .ok ⟨i,.refund,x,b.terms.creditor,l.excess,0⟩ := by
  have receipt : 0 < l.received := by
    rw [← (line_bounds l).2.1]
    exact Nat.lt_of_lt_of_le pos (Nat.le_add_left ..)
  rcases st.origin l (Compare.D.findSource hit).1 receipt with
    ⟨x,w,n,r,s,ev,f,_,_,_,ex⟩|⟨_,_,_,_,_,_,_,_,ex⟩
  · have bear : l.bearer = some x := by simp [Line.bearer,f]
    refine ⟨x,w,n,ev,bear,?_,ex,?_⟩
    · rw [ex] at pos; exact Nat.lt_of_sub_pos pos
    · refine (query_iff st.sound.balance).mpr
        ⟨⟨l,hit,True.intro,bear,pos,x,w,?_,fun _ => rfl,rfl,rfl⟩,?_,?_,rfl,rfl,?_⟩
      · simp [attribution,ev]
      · intro q paid same; rw [st.credit _ _ paid] at same; contradiction
      · rw [show Path.refund.pool = .excess from rfl,unreturned st]; exact Nat.zero_le _
      · exact (unreturned st _).symm
  rw [ex] at pos; contradiction

theorem refund_iff {p : Rules} {b : Book} (st : State p b) (i : EventId) (c : Claim) :
    query p b i .refund = .ok c ↔
    ∃ l x w n, b.lookup i = some l ∧ l.event.fact = .paid x b.terms.creditor w n ∧
      l.prior < n ∧ l.excess = n - l.prior ∧ l.bearer = some x ∧
      c = ⟨i,.refund,x,b.terms.creditor,n-l.prior,0⟩ := by
  constructor
  · intro h
    obtain ⟨l,_,hit,_,_,_,_,_,_,pos,_⟩ := evidence st h
    obtain ⟨x,w,n,ev,own,lt,eq,r⟩ := refund_calc st hit pos
    exact ⟨l,x,w,n,hit,ev,lt,eq,own,by rw [← eq]; exact Except.ok.inj (h.symm.trans r)⟩
  · rintro ⟨l,x,w,n,hit,ev,lt,eq,_,rfl⟩
    have pos : 0 < l.excess := by rw [eq]; exact Nat.sub_pos_of_lt lt
    obtain ⟨_,_,_,ev',_,_,_,r⟩ := refund_calc st hit pos
    cases (Fact.paid.inj (ev'.symm.trans ev)).1
    rw [← eq]; exact r

def unrestricted : Allows := fun _ _ => True

theorem refunds_exact {p : Rules} {a : Allows} {b : Book} {π : Plan}
    (st : State p b) (ok : Consistent p a b π)
    (basis : ∀ l ∈ b.entries, 0 < l.excess → a l.event.id .refund) :
    reserved p b π .excess = b.excess := by
  apply totalEq
  intro l mem
  by_cases pos : 0 < l.excess
  · have hit := (uniqueLine st.sound.once mem).1
    obtain ⟨x,_,_,_,_,_,_,r⟩ := refund_calc st hit pos
    have src := ((query_iff st.sound.balance).mp r).1
    obtain ⟨q,pick⟩ := ok.complete _ .excess .refund ⟨rfl,basis l mem pos,_,_,_,src⟩
    obtain ⟨pool,_,_,_,_,_,_,bg,_⟩ := ok.basis _ _ _ _ hit pick
    have only : q = .refund := by cases q <;> first | rfl | contradiction
    subst q
    simp [outstanding,pick,r,Claim.due]
  have le := individual st ok .excess mem
  simp only [value,Money] at le pos ⊢
  omega


theorem reject_refund {i : Input} {e : Event} {y w n : Nat} (mem : e ∈ i.raw.events)
    (payer : e.fact = .paid i.raw.terms.creditor y w n) :
    ∃ err, Timeline.prepare i.raw = .error err ∧ Model.evaluate i = .error (.chronology err) := by
  cases h : Timeline.prepare i.raw with
  | error err => exact ⟨err,rfl,by simp [Model.evaluate,h]⟩
  | ok g =>
    have v := ((Timeline.prepare_iff ..).mp h).1
    obtain ⟨xs,ys,eq⟩ := VChecks.splitEvent mem
    have d := v.distinct
    have names := (v.atRow xs _ ys eq).named
    simp [Timeline.Named, Timeline.nonCreditor, Timeline.debtorRole, payer,
      d.1,d.2.1,d.2.2.1] at names



def returnAttempt : Input := VChecks.inp
  [VChecks.op, VChecks.paid 2 2 2, VChecks.e 3 3 (.paid 1 2 1 1)] 3
  { VChecks.p with reimbursements := [⟨3,2,.refund⟩] } (Compare.D.terms 1)

theorem return_boundary :
    (Ledger.evaluate returnAttempt.raw (ledger returnAttempt.raw returnAttempt.rules)).map
      (fun b => (b.remaining,b.excess,b.reimbursed 2 .excess)) = .ok (0,1,1) ∧
    Model.evaluate returnAttempt =
      .error (.chronology (.atEvent 2 (VChecks.e 3 3 (.paid 1 2 1 1)) (.wrongPerson .payer 1))) ∧
    Compare.D.enquire {returnAttempt with raw := {returnAttempt.raw with events := returnAttempt.raw.events.take 2}}
      2 .refund = .ok (0,1,.ok ⟨2,.refund,2,1,1,0⟩) := by
  exact ⟨rfl,rfl,rfl⟩

end Mixed.E
