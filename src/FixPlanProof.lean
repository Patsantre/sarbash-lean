import FixPlan
import Safety

set_option autoImplicit false
namespace Revision.PlanCheck
open Life Life.Ledger Mixed
variable {i : Input} {z : Answer} {j : EventId} {q : Path} {r : Issue}



def Unconfirmed (z : Answer) (r : Issue) : Prop :=
  ∃ l ∈ z.principal.book.entries, ∃ d y why,
    l.flow = .reimbursement r.source r.path d why ∧
    l.event.id = r.payment ∧ l.event.fact = .paid d y d r.amount ∧
    0 < r.amount ∧ r.path.pool = .credited ∧
    ∃ src, z.principal.book.lookup r.source = some src ∧
      E.status (E.onIssue z.evidence.facts src.event) r.path = r.reason ∧
      r.reason ≠ .supported



def Compatible (z : Answer) (π : E.Plan) : Prop :=
  E.Consistent z.principal.rules (E.allowed z.evidence.facts z.principal.book)
    z.principal.book π



def Preserves (z : Answer) : Prop :=
  ∃ π, Compatible z π ∧ ∀ k, π k .credited = z.evidence.select k .credited

theorem state (ok : Revision.evaluate i = .ok z) :
    E.State z.principal.rules z.principal.book := by
  have h := (accepted ok).1
  rw [((Model.graph ..).mp h).reading]
  exact E.calculated h

private theorem filterMap_mem {ls : List Line} :
    r ∈ ls.filterMap (inspect z) ↔ ∃ l ∈ ls, inspect z l = some r := by
  induction ls with
  | nil => simp [List.filterMap]
  | cons l ls ih =>
    have atHead : (∃ k ∈ l :: ls, inspect z k = some r) ↔
        inspect z l = some r ∨ ∃ k ∈ ls, inspect z k = some r := by
      simp only [List.mem_cons]
      constructor
      · rintro ⟨k,h,val⟩
        rcases h with rfl | mem
        · exact .inl val
        exact .inr ⟨k,mem,val⟩
      · rintro (v|⟨k,mem,v⟩)
        · exact ⟨l,.inl rfl,v⟩
        exact ⟨k,.inr mem,v⟩
    rw [atHead,←ih]
    cases e : inspect z l <;> simp [List.filterMap,e,eq_comm]

theorem mem_iff (ok : Revision.evaluate i = .ok z) :
    r ∈ diagnose z ↔ Unconfirmed z r := by
  rw [diagnose,filterMap_mem]
  constructor
  · rintro ⟨l,mem,found⟩
    unfold inspect at found
    split at found
    · next j q d why flow =>
        split at found
        · next cr =>
            split at found
            · contradiction
            next src hit =>
              dsimp only at found
              split at found
              · contradiction
              next bad =>
                cases Option.some.inj found
                obtain ⟨u,y,n,m,_,_,_,pay,_⟩ := (state ok).actual l mem j q d why flow
                have size : l.amount = n := by simp [Line.amount,pay.event]
                exact ⟨l,mem,d,y,why,flow,rfl,by simpa only [size] using pay.event,
                  size.symm ▸ pay.size,cr,src,hit,rfl,bad⟩
        · contradiction
    · contradiction
  · rintro ⟨l,mem,d,y,why,flow,id,paid,_,cr,src,hit,status,bad⟩
    exact ⟨l,mem,by simp [inspect,flow,cr,hit,status,bad,id,Line.amount,paid]⟩



theorem visible_payment (ok : Revision.evaluate i = .ok z) (found : r ∈ diagnose z) :
    ∃ e ∈ z.events, e.id = r.payment ∧ e.day ≤ i.story.raw.asOf ∧
      (∃ d y, e.fact = .paid d y d r.amount) ∧
      (⟨r.payment, r.source, r.path⟩ : Model.Recourse) ∈ i.story.rules.reimbursements := by
  obtain ⟨l,mem,d,y,why,flow,id,paid,_⟩ := (mem_iff ok).mp found
  obtain ⟨_,_,_,_,_,_,_,pay,_⟩ := (state ok).actual l mem _ _ _ _ flow
  have base := (Model.graph ..).mp (accepted ok).1
  have ev : l.event ∈ z.principal.book.events := List.mem_map.mpr ⟨l,mem,rfl⟩
  rw [(Ledger.evaluate_sound base.money).2] at ev
  obtain ⟨raw,debt,day⟩ := (Timeline.prepared_mem base.prepared _).mp ev
  refine ⟨l.event,?_,id,day,⟨d,y,paid⟩,?_⟩
  · rw [(accepted ok).2.2.2.1]
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp raw).1,by simp [show
      l.event.debt = i.story.raw.terms.debt from debt, show l.event.day ≤ i.story.raw.asOf from day]⟩
  · rw [←id]
    have tag := pay.tag
    rw [base.reading] at tag
    have item : (⟨l.event.id,r.source,r.path⟩ : Model.Recourse) ∈
        (principalInput i.story).rules.reimbursements.filter (fun a => a.payment == l.event.id) := by
      rw [tag]
      exact List.mem_cons_self ..
    exact (List.mem_filter.mp (List.mem_filter.mp item).1).1



theorem reported_iff (ok : Revision.evaluate i = .ok z) :
    (∃ r ∈ diagnose z, r.source = j ∧ r.path = q) ↔
    E.Paid z.principal.book j q ∧ ¬ E.allowed z.evidence.facts z.principal.book j q := by
  constructor
  · rintro ⟨r,found,rfl,rfl⟩
    obtain ⟨l,mem,d,y,why,flow,_,_,_,_,src,hit,status,bad⟩ := (mem_iff ok).mp found
    exact ⟨⟨l,mem,d,why,flow⟩,fun h => bad (status.symm.trans ((E.allowed_here hit _).mp h))⟩
  · rintro ⟨paid,no⟩
    have st := state ok
    have cr := st.credit _ _ paid
    obtain ⟨c,query⟩ := st.settled _ _ paid
    obtain ⟨⟨src,hit,_⟩,_⟩ := (E.query_iff st.sound.balance).mp query
    obtain ⟨l,mem,d,why,flow⟩ := paid
    have bad : E.status (E.onIssue z.evidence.facts src.event) q ≠ .supported :=
      fun sup => no ((E.allowed_here hit _).mpr sup)
    refine ⟨⟨l.event.id,j,q,l.amount,E.status (E.onIssue z.evidence.facts src.event) q⟩,filterMap_mem.mpr ⟨l,mem,?_⟩,rfl,rfl⟩
    simp only [inspect,flow,cr,hit,if_pos,if_neg bad]

theorem empty_iff_supported (ok : Revision.evaluate i = .ok z) :
    diagnose z = [] ↔ E.FitsPayments (E.allowed z.evidence.facts z.principal.book)
      z.principal.book := by
  constructor
  · intro nil k p paid
    apply Classical.byContradiction
    intro no
    obtain ⟨a,mem,_⟩ := (reported_iff ok).mpr ⟨paid,no⟩
    rw [nil] at mem
    contradiction
  · intro fits
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a mem
    obtain ⟨paid,no⟩ := (reported_iff ok).mp ⟨a,mem,rfl,rfl⟩
    exact no (fits _ _ paid)

theorem empty_iff_compatible (ok : Revision.evaluate i = .ok z) :
    diagnose z = [] ↔ ∃ π, Compatible z π :=
  (empty_iff_supported ok).trans (E.consistent_iff (state ok)).symm

theorem preserves_sufficient (ok : Revision.evaluate i = .ok z) (h : Preserves z) :
    diagnose z = [] := by
  obtain ⟨π,plan,_⟩ := h
  exact (empty_iff_compatible ok).mpr ⟨π,plan⟩


theorem once (ok : Revision.evaluate i = .ok z) (id : EventId) :
    occurrences id ((diagnose z).map Issue.payment) ≤ 1 := by
  have bound (ls : List Line) :
      occurrences id ((ls.filterMap (inspect z)).map Issue.payment) ≤
      occurrences id ((ls.map Line.event).map Event.id) := by
    induction ls with
    | nil => exact Nat.le_refl _
    | cons l ls ih =>
      cases e : inspect z l with
      | none =>
        simp only [List.filterMap,e,List.map_cons,occurrences]
        exact Nat.le_trans ih (Nat.le_add_left ..)
      | some a =>
        have eq : a.payment = l.event.id := by
          unfold inspect at e
          repeat' first | contradiction | split at e | dsimp only at e
          cases Option.some.inj e
          rfl
        simp only [List.filterMap,e,List.map_cons,occurrences,eq]
        exact Nat.add_le_add_left ih _
  exact Nat.le_trans (bound _) ((state ok).sound.once id)



theorem finding (ok : Revision.evaluate i = .ok z) (found : r ∈ diagnose z) :
    ∃ c, z.review r.source r.path = .conditional c r.reason ∧
      c.source = r.source ∧ c.path = r.path ∧
      0 < r.amount ∧ r.amount ≤ c.recovered ∧
      c.recovered = z.principal.book.reimbursed r.source .credited := by
  obtain ⟨l,mem,d,y,why,flow,_,paid,pos,cr,src,hit,status,bad⟩ := (mem_iff ok).mp found
  have st := state ok
  obtain ⟨c,h⟩ := st.settled _ _ ⟨l,mem,d,why,flow⟩
  obtain ⟨_,_,_,source,path,amount⟩ := (E.query_iff st.sound.balance).mp h
  rw [cr] at amount
  refine ⟨c,?_,source,path,pos,?_,amount⟩
  · rw [Answer.review,if_pos (by simp [cr])]
    simp [E.assess,h,hit,status,bad]
  · rw [amount]
    have le := E.rowLe (fun x => x.reimbursed r.source .credited) mem
    have eq : l.reimbursed r.source .credited = r.amount := by
      simp [Line.reimbursed,flow,cr,Line.amount,paid]
    exact eq ▸ le


def Across (i : Input) (z : Answer) (π : E.Plan) : Prop :=
  ∀ xs ys, visible (principalInput i.story).raw = xs ++ ys →
    ∃ b, B.Slice i.story.raw.terms (principalInput i.story).rules z.principal.book xs ys b ∧
      E.Consistent (principalInput i.story).rules (E.allowed i.evidence.facts b) b π

theorem prefixes (ok : Revision.evaluate i = .ok z) {π : E.Plan}
    (plan : Compatible z π) : Across i z π := by
  have run := (accepted ok).1
  have base := (Model.graph ..).mp run
  intro xs ys cut
  obtain ⟨b,s⟩ := B.prefixes run _ _ cut
  have earlier : E.State (principalInput i.story).rules b := by
    apply E.reached _ s.actual
    intro e mem dest who n
    have event : e ∈ z.principal.h.events := by
      rw [← ((Timeline.prepare_iff ..).mp base.prepared).2.2]
      change e ∈ visible (principalInput i.story).raw
      rw [cut]
      exact List.mem_append_of_mem_left _ mem
    have no := Compare.D.noCreditor run event (toWho := dest) (whom := who) (n := n)
    rw [← ((Timeline.prepare_iff ..).mp base.prepared).2.2] at no
    exact no
  unfold Compatible at plan
  rw [base.reading,(accepted ok).2.2.2.2] at plan
  exact ⟨b,s,E.local_plan (E.run_extends s.suffixRun) earlier (E.calculated run) plan⟩

theorem one_plan (ok : Revision.evaluate i = .ok z) :
    diagnose z = [] ↔ ∃ π, Compatible z π ∧ Across i z π := by
  rw [empty_iff_compatible ok]
  exact ⟨fun ⟨π,h⟩ => ⟨π,h,prefixes ok h⟩,fun ⟨π,h,_⟩ => ⟨π,h⟩⟩


theorem same_diagnosis (z : Answer) (sel : E.Plan) :
    diagnose {z with evidence := {z.evidence with select := sel}} = diagnose z := by
  unfold diagnose
  have same : inspect {z with evidence := {z.evidence with select := sel}} = inspect z := by
    funext l
    unfold inspect
    cases l.flow <;> rfl
  rw [same]

theorem journal (z : Answer) :
    check .journal z = .ok ⟨z, diagnose z⟩ := by
  simp [check]

theorem strict_iff (ok : Revision.evaluate i = .ok z) {out : Report} :
    check .requirePlan z = .ok out ↔ out = ⟨z, []⟩ ∧ ∃ π, Compatible z π := by
  rw [← empty_iff_compatible ok]
  cases h : diagnose z <;> simp [check,h,eq_comm]

theorem refusal_iff (ok : Revision.evaluate i = .ok z) {xs : List Issue} :
    check .requirePlan z = .error xs ↔
      xs = diagnose z ∧ ¬ ∃ π, Compatible z π := by
  rw [← empty_iff_compatible ok]
  cases h : diagnose z <;> simp [check,h,eq_comm]

theorem initial_error (m : Mode) {e : Revision.Error} :
    run m i = .error (.initial e) ↔ Revision.evaluate i = .error e := by
  cases h : Revision.evaluate i with
  | error => simp [run,h]
  | ok a => cases v : check m a <;> simp [run,h,v,Except.mapError]

theorem journal_run {out : Report} :
    run .journal i = .ok out ↔
      Revision.evaluate i = .ok out.answer ∧ out.issues = diagnose out.answer := by
  cases out
  cases h : Revision.evaluate i <;> simp [run,h,journal,Except.mapError,eq_comm]
  rintro rfl
  rfl

theorem strict_run {out : Report} :
    run .requirePlan i = .ok out ↔
      Revision.evaluate i = .ok out.answer ∧ out.issues = [] ∧ ∃ π, Compatible out.answer π := by
  cases h : Revision.evaluate i with
  | error => simp [run,h]
  | ok a =>
    have bridge : run .requirePlan i = .ok out ↔ check .requirePlan a = .ok out := by
      cases v : check .requirePlan a <;> simp [run,h,v,Except.mapError]
    rw [bridge,strict_iff h]
    cases out
    simp
    constructor
    · rintro ⟨⟨rfl,rfl⟩,plan⟩
      exact ⟨rfl,rfl,plan⟩
    · rintro ⟨rfl,rfl,plan⟩
      exact ⟨⟨rfl,rfl⟩,plan⟩

theorem refusal_run {xs : List Issue} :
    run .requirePlan i = .error (.unsupported xs) ↔
      ∃ a, Revision.evaluate i = .ok a ∧ xs = diagnose a ∧ xs ≠ [] ∧
        ¬ ∃ π, Compatible a π := by
  cases h : Revision.evaluate i with
  | error => simp [run,h]
  | ok a =>
    have bridge : run .requirePlan i = .error (.unsupported xs) ↔
        check .requirePlan a = .error xs := by
      cases v : check .requirePlan a <;> simp [run,h,v,Except.mapError]
    rw [bridge,refusal_iff h]
    simp only [Except.ok.injEq]
    constructor
    · rintro ⟨rfl,no⟩
      exact ⟨a,rfl,rfl,fun nil => no ((empty_iff_compatible h).mp nil),no⟩
    · rintro ⟨_,rfl,eq,_,no⟩
      exact ⟨eq,no⟩

end Revision.PlanCheck
