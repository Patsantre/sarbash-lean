import FixFilingFuture



set_option autoImplicit false
namespace Revision.FilingReview
open Life Life.Ledger Mixed

variable {i u : Input} {z y : Answer} {a b : Audit} {fs : List Filing}
  {r : Row} {f : Filing} {es : List Event} {j : EventId}

private theorem same_receipts (p q : Model.Rules) (xs : List Event)
    (same : ∀ e ∈ xs, marks p e = marks q e) :
    receipts p (xs.filter (separate p)) = receipts q (xs.filter (separate q)) := by
  unfold receipts
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have m := same e (List.mem_cons_self ..)
    have sep : separate p e = separate q e := by rw [separate,separate,m]
    have read : readReceipt p e = readReceipt q e := by rw [readReceipt,readReceipt,m]
    have tail := ih (fun x h => same x (List.mem_cons_of_mem e h))
    cases h : separate q e <;> simp [List.filter_cons,sep,h,List.filterMap,read,tail]

theorem payments_extend
    (tape : visible u.story.raw = visible i.story.raw ++ es)
    (marksSame : ∀ e ∈ visible i.story.raw, marks u.story.rules e = marks i.story.rules e) :
    payments u = payments i ++ receipts u.story.rules (es.filter (separate u.story.rules)) := by
  unfold payments returns
  rw [tape,filter_join,receipts_join,same_receipts _ _ _ marksSame]



theorem prior_stable {d : Day} {o : Nat}
    (tape : visible u.story.raw = visible i.story.raw ++ es)
    (marksSame : ∀ e ∈ visible i.story.raw, marks u.story.rules e = marks i.story.rules e)
    (later : ∀ e ∈ es, earlier d o e = false) :
    prior u j d o = prior i j d o := by
  have nil : preceding d o (fromSource j
      (receipts u.story.rules (es.filter (separate u.story.rules)))) = [] := by
    apply List.filter_eq_nil.mpr
    intro t mem h
    have raw := (List.mem_filter.mp (mem_receipts.mp (List.mem_filter.mp mem).1).1).1
    rw [later _ raw] at h
    contradiction
  unfold prior preceding fromSource at *
  rw [payments_extend tape marksSame,filter_join,filter_join,nil,List.append_nil]



private theorem same_basis (one : evaluate i = .ok z) (two : evaluate u = .ok y)
    (terms : u.story.raw.terms = i.story.raw.terms)
    (rules : (principalInput u.story).rules = (principalInput i.story).rules)
    (same : visible (principalInput u.story).raw = visible (principalInput i.story).raw) :
    basis y.principal j = basis z.principal j := by
  have oi := (accepted one).1
  have ou := (accepted two).1
  have first := (B.real_run oi).2
  have second := (B.real_run ou).2
  have terms' : (principalInput u.story).raw.terms = (principalInput i.story).raw.terms := terms
  rw [same,terms',rules] at second
  have eq := Except.ok.inj (second.symm.trans first)
  have contract {story : Model.Input} {a : Model.Answer} (ok : Model.evaluate story = .ok a) :
      a.security.contract = B.contract story.raw.terms (visible story.raw) := by
    have g := (Model.graph ..).mp ok
    obtain ⟨_,_,report⟩ := Surety.evaluated g.cover
    rw [report]
    change Surety.policy a.h = _
    rw [Surety.policy,Compare.A.visible_all (Model.whole g).1,
      ← ((Timeline.prepare_iff ..).mp g.prepared).2.2]
    rfl
  have samePolicy := contract ou
  rw [same,terms',← contract oi] at samePolicy
  simp only [basis,candidate,repeatScope,eq,samePolicy,beq_self_eq_true,↓reduceIte]

private theorem no_tie {es : List Event} (f : Filing) (xs : List Event)
    (apart : ∀ e ∈ es, sameTime f e.day e.order = false) :
    (xs ++ es).find? (fun e => sameTime f e.day e.order) =
      xs.find? (fun e => sameTime f e.day e.order) := by
  induction xs with
  | nil =>
    simp only [List.nil_append,List.find?]
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp [List.find?,apart _ (List.mem_cons_self ..),ih (fun x mem =>
        apart x (List.mem_cons_of_mem e mem))]
  | cons x xs ih => simp [List.find?,ih]

private theorem simultaneous {d : Day} (f : Filing) (fs : List Filing) (day : f.day ≤ d) :
    (visibleFilings d fs).filter (fun g => sameTime f g.day g.order) =
      fs.filter (fun g => sameTime f g.day g.order) := by
  induction fs with
  | nil => rfl
  | cons g gs ih =>
    unfold visibleFilings at *
    cases h : sameTime f g.day g.order with
    | false =>
      by_cases seen : g.day ≤ d <;> simp [List.filter_cons,seen,h,ih]
    | true =>
      have seen : g.day ≤ d := by
        have eq := (Bool.and_eq_true ..).mp h
        rw [← (beq_iff_eq ..).mp eq.1]
        exact day
      simp [List.filter_cons,seen,h,ih]




theorem persists (old : run i fs = .ok a) (new : run u fs = .ok b)
    (mem : r ∈ a.rows)
    (terms : u.story.raw.terms = i.story.raw.terms)
    (rules : (principalInput u.story).rules = (principalInput i.story).rules)
    (tape : visible u.story.raw = visible i.story.raw ++ es)
    (marksSame : ∀ e ∈ visible i.story.raw, marks u.story.rules e = marks i.story.rules e)
    (extra : ∀ e ∈ es, separate u.story.rules e = true)
    (seen : r.filing.day ≤ u.story.raw.asOf)
    (later : ∀ e ∈ es, r.filing.day < e.day ∨
      r.filing.day = e.day ∧ r.filing.order < e.order) :
    r ∈ b.rows := by
  have primary : visible (principalInput u.story).raw = visible (principalInput i.story).raw := by
    rw [project_core,project_core,tape,filter_join]
    have empty : es.filter (fun e => !separate u.story.rules e) = [] :=
      List.filter_eq_nil.mpr (fun e mem => by simp [extra e mem])
    rw [empty,List.append_nil]
    generalize visible i.story.raw = xs at marksSame ⊢
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      have sep : separate u.story.rules e = separate i.story.rules e := by
        rw [separate,separate,marksSame e (List.mem_cons_self ..)]
      simp only [List.filter_cons,sep,ih (fun x h => marksSame x (List.mem_cons_of_mem e h))]
  have ev1 := (run_iff.mp old).1
  have ev2 := (run_iff.mp new).1
  have apart : ∀ e ∈ es, sameTime r.filing e.day e.order = false := by
    intro e me
    have time := later e me
    simp only [sameTime,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
    simp only [Day] at *
    omega
  have after : ∀ e ∈ es, earlier r.filing.day r.filing.order e = false := by
    intro e me
    have time := later e me
    apply Bool.eq_false_iff.mpr
    intro early
    have beforeF := earlier_iff.mp early
    simp only [Day] at *
    omega
  obtain ⟨submitted,day,basisEq,previous,col⟩ := (mem_rows old).mp mem
  refine (mem_rows new).mpr ⟨submitted,seen,?_,?_,?_⟩
  · rw [same_basis ev1 ev2 terms rules primary,basisEq]
  · rw [prior_stable tape marksSame after,previous]
  · rw [col,(accepted ev1).2.2.2.1,(accepted ev2).2.2.2.1,tape]
    unfold conflict
    rw [no_tie _ _ apart,simultaneous _ _ day,simultaneous _ _ seen]

end Revision.FilingReview
