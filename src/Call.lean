import Coupling
set_option autoImplicit false
namespace Life.Model


theorem heard {i : Input} {a : Answer} (d : Derivation i a)
    {c : Hearing} (hc : a.call = some c) :
    ∃ q b s, a.security.facts.callSent = some q ∧ q.sent ∈ visible a.h ∧
      q.sent.fact = .demand a.h.terms.surety q.amount ∧
      Ledger.evaluate (prior a.h q.sent) (ledger (prior a.h q.sent) a.rules) = .ok b ∧
      Surety.evaluate (prior a.h q.sent) (facts (prior a.h q.sent) a.rules b false) = .ok s ∧
      bindCall (prior a.h q.sent) a.rules b s q = .ok c := by
  have ok := d.call
  rw [hc] at ok
  unfold inspect at ok
  split at ok
  · contradiction
  split at ok
  · cases ok
  next q sent =>
    split at ok
    · next filed =>
      simp [onFile] at filed
      have h : hearing a.h a.rules q = .ok c := by
        cases hh : hearing a.h a.rules q <;> simp [hh,Except.map] at ok
        exact congrArg _ ok
      simp only [hearing] at h
      split at h
      · contradiction
      next b balance =>
        split at h
        · contradiction
        next s cover =>
          exact ⟨q,b,s,sent,filed.1.1,by rw [filed.1.2,filed.2],balance,cover,h⟩
    · contradiction

def Linked (u : History) (s : Surety.Report) (l : Link) : Prop :=
  (∃ k, s.contract = some k ∧ k.issued.id = l.policy ∧ k.issued ∈ visible u ∧
    k.issued.fact = .security u.terms.original k.limit k.subsidiary ∧
    (k.subsidiary = true → l.primary ≠ none)) ∧
  ∀ id, l.primary = some id → ∃ r, s.facts.demand = some r ∧ r.sent.id = id ∧
    r.person = l.forWhom ∧ r.sent ∈ visible u ∧
    r.sent.fact = .demand l.forWhom r.amount

theorem binding {u : History} {p : Rules} {b : Ledger.Book}
    {s : Surety.Report} {q : Surety.Request} {c : Hearing} {l : Link}
    (cover : Surety.evaluate u (facts u p b false) = .ok s)
    (link : p.link = some l) (ok : bindCall u p b s q = .ok c) :
    l.call = q.sent.id ∧ Linked u s l ∧ c.request = q ∧ c.preceding = u ∧
    c.rest = b.remaining ∧ c.spent = b.creditedBy .surety ∧ c.target = some l ∧
    ∃ x, side s l.forWhom = some x ∧ x.person = l.forWhom ∧ c.position = some x ∧
      c.assessment = some (estimate p b s x) ∧ c.within = (estimate p b s x).within q.amount := by
  simp only [bindCall,link] at ok
  split at ok
  · contradiction
  next ids =>
    split at ok
    · contradiction
    next primary =>
      split at ok
      · contradiction
      next sub =>
        split at ok
        · contradiction
        next x selected =>
          cases ok
          have ids' : l.call = q.sent.id ∧ s.contract.map (fun k => k.issued.id) = some l.policy := by
            simpa using ids
          have person : x.person = l.forWhom := by
            unfold side at selected
            split at selected
            · cases selected; apply Eq.symm; simpa using (by assumption : (l.forWhom == s.original.person) = true)
            split at selected
            · cases selected; apply Eq.symm; simpa using (by assumption : (l.forWhom == s.incoming.person) = true)
            contradiction
          refine ⟨ids'.1,⟨?_,?_⟩,rfl,rfl,rfl,rfl,rfl,x,selected,person,rfl,rfl,rfl⟩
          · obtain ⟨v,_,eq⟩ := Surety.evaluated cover
            cases hk : s.contract with
            | none => simp [hk] at ids'
            | some k =>
              have pol : Surety.policy u = some k := by rw [eq] at hk; exact hk
              obtain ⟨mem,kind⟩ := Surety.policySource pol
              refine ⟨k,rfl,by simpa [hk] using ids'.2,mem,kind,?_⟩
              intro yes missing
              simp [missing,hk,yes,Option.any] at sub
          · intro id ref
            cases hd : s.facts.demand with
            | none => simp [ref,hd,Option.any] at primary
            | some r =>
              simp [ref,hd,Option.any,onFile] at primary
              exact ⟨r,rfl,primary.1.1,primary.1.2,primary.2.1,by rw [primary.2.2,primary.1.2]⟩

theorem atHearing {i : Input} {a : Answer} (d : Derivation i a)
    {c : Hearing} (hc : a.call = some c) {l : Link} (lk : a.rules.link = some l) :
    ∃ b s x, a.security.facts.callSent = some c.request ∧ c.request.sent ∈ visible a.h ∧
      c.request.sent.fact = .demand a.h.terms.surety c.request.amount ∧
      c.preceding = prior a.h c.request.sent ∧
      Ledger.evaluate c.preceding (ledger c.preceding a.rules) = .ok b ∧
      c.rest = b.remaining ∧ c.spent = b.creditedBy .surety ∧
      Surety.evaluate c.preceding (facts c.preceding a.rules b false) = .ok s ∧
      c.target = some l ∧ l.call = c.request.sent.id ∧ Linked c.preceding s l ∧
      side s l.forWhom = some x ∧ x.person = l.forWhom ∧ c.position = some x ∧
      c.assessment = some (estimate a.rules b s x) ∧
      c.within = (estimate a.rules b s x).within c.request.amount := by
  obtain ⟨q,b,s,sent,mem,kind,money,cover,ok⟩ := heard d hc
  obtain ⟨id,linked,req,priorEq,rest,spent,target,x,selected,person,pos,cap,w⟩ :=
    binding cover lk ok
  rw [priorEq,req]
  exact ⟨b,s,x,sent,mem,kind,rfl,money,rest,spent,cover,target,id,linked,selected,person,pos,cap,w⟩

theorem unlinked {i : Input} {a : Answer} (d : Derivation i a) {c : Hearing}
    (sent : a.call = some c) (missing : i.rules.link = none) : c.within = none := by
  obtain ⟨q,b,s,_,_,_,_,_,ok⟩ := heard d sent
  simp only [bindCall,d.reading,missing] at ok
  cases ok
  rfl

theorem beforeClose (day : Day) :
    Surety.elapsed day false day = false ∧ Surety.elapsed day true day = true ∧
    Surety.missed day false .full day none = some false ∧
    Surety.missed day true .full day none = some true := by
  simp [Surety.elapsed,Surety.missed,Surety.observedDay,Option.any]

end Life.Model
