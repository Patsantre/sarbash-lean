import EqA

set_option autoImplicit false
namespace Compare.A
open Life Life.Model
open Life.Transfer (Evidence Mark Pact Receipt Dispatch Decline)
open Obligations.Surety (Moment)



def Relevant (x : Event) : Prop :=
  Transfer.pactOf x ≠ none ∨ Transfer.consentOf x ≠ none ∨
    Transfer.declineOf x ≠ none ∨ Transfer.dispatchOf x ≠ none ∨ Transfer.receiptOf x ≠ none

def PortionAt (h g : History) (q : Moment) : Prop :=
  ∀ x, Relevant x →
    (x ∈ visible g ↔ x ∈ visible h ∧ q.before (atEvent x) = false)

private theorem cut_source {h g : History} {q : Moment} (port : PortionAt h g q)
    {α : Type} (read : Event → Option α) (pos : α → Mark)
    (key : ∀ x a, read x = some a → Relevant x ∧ pos a = Transfer.mark x)
    (a : α) :
    a ∈ (visible g).filterMap read ↔
      a ∈ (visible h).filterMap read ∧ q.before (stamp (pos a)) = false := by
  rw [Transfer.indexIff,Transfer.indexIff]
  constructor
  · rintro ⟨x,m,fx⟩
    obtain ⟨rel,k⟩ := key x a fx
    obtain ⟨inside,time⟩ := (port x rel).mp m
    exact ⟨⟨x,inside,fx⟩,by rw [k];exact time⟩
  rintro ⟨⟨x,m,fx⟩,time⟩
  obtain ⟨rel,k⟩ := key x a fx
  rw [k] at time
  exact ⟨x,(port x rel).mpr ⟨m,time⟩,fx⟩

private theorem uniqueHead {α : Type} {l : List α} (once : l.get? 1 = none) {x : α}
    (mem : x ∈ l) : l.head? = some x := by
  rcases one _ once with no | ⟨y,yes⟩
  · rw [no] at mem; contradiction
  rw [yes] at mem ⊢; simp at mem; rw [mem];rfl

private theorem unique_letter (h : History) (c : Timeline.Canonical h) (d : Dispatch)
    (r : Receipt) (m : r ∈ (events h).receipts) (target : r.dispatch = d.src.id) :
    ((events h).receipts.filter (fun x => x.dispatch == d.src.id)).head? = some r := by
  have uniq (x : Receipt) (mx : x ∈ (events h).receipts) (eq : x.dispatch = d.src.id) :
      x = r := by
    obtain ⟨p,hp,_,_,fp⟩ := (Transfer.sourceIff h Transfer.receiptOf x).mp mx
    obtain ⟨y,hy,_,_,fy⟩ := (Transfer.sourceIff h Transfer.receiptOf r).mp m
    have same := c.valid.single (s := .delivered d.src.id) hp hy
      (by rw [((Transfer.receiptIff _ _).mp fp).2,eq];rfl)
      (by rw [((Transfer.receiptIff _ _).mp fy).2,target];rfl)
    rw [same] at fp
    exact Option.some.inj (fp.symm.trans fy)
  have contains : r ∈ (events h).receipts.filter (fun x => x.dispatch == d.src.id) :=
    List.mem_filter.mpr ⟨m,(beq_iff_eq _ _).mpr target⟩
  cases l : ((events h).receipts.filter (fun x => x.dispatch == d.src.id)) with
  | nil => rw [l] at contains;contradiction
  | cons x xs =>
    have head : x ∈ (events h).receipts.filter (fun x => x.dispatch == d.src.id) :=
      by rw [l];exact .head ..
    obtain ⟨xm,hx⟩ := List.mem_filter.mp head
    rw [uniq x xm ((beq_iff_eq _ _).mp hx)];rfl

private theorem letter_iff (t : Terms) (h : History) (c : Timeline.Canonical h)
    (l : Links t (events h)) (z : Moment × Moment) :
    letter t (events h) = some z ↔
      ∃ d ∈ (events h).dispatches, d.recipient = t.creditor ∧
        ∃ r ∈ (events h).receipts, r.dispatch = d.src.id ∧
          z = (stamp d.src,stamp r.src) := by
  constructor
  · intro hit
    cases hd : ((events h).sentTo t.creditor).head? with
    | none => simp [letter,hd,bind,Option.bind] at hit
    | some d =>
      cases hr : ((events h).receipts.filter (fun m => m.dispatch == d.src.id)).head? with
      | none => simp [letter,hd,hr,bind,Option.bind] at hit
      | some r =>
        obtain ⟨md,ed⟩ := List.mem_filter.mp (hdMem hd)
        obtain ⟨mr,er⟩ := List.mem_filter.mp (hdMem hr)
        simp [letter,hd,hr,bind,Option.bind,pure] at hit
        exact ⟨d,md,(beq_iff_eq _ _).mp ed,r,mr,(beq_iff_eq _ _).mp er,hit.symm⟩
  rintro ⟨d,md,who,r,mr,key,rfl⟩
  have head := uniqueHead l.oneS (x := d) (List.mem_filter.mpr ⟨md,(beq_iff_eq _ _).mpr who⟩)
  simp [letter,head,unique_letter h c d r mr key,bind,Option.bind,pure]

private theorem refusal_iff (t : Terms) (e : Evidence) (l : Links t e) (u : Moment) :
    objection e = some u ↔ ∃ d ∈ e.declines, d.effective = true ∧ stamp d.src = u := by
  rcases one _ l.oneV with no | ⟨v,yes⟩
  · simp [objection,no,bind,Option.bind]
  cases b : v.effective <;> simp [objection,yes,b,bind,Option.bind]

structure Truncated (t : Terms) (e small : Evidence) (q : Moment) : Prop where
  pact : ∀ a, a ∈ small.pacts ↔ a ∈ e.pacts ∧ q.before (stamp a.src) = false
  consent : ∀ m, m ∈ small.consents ↔ m ∈ e.consents ∧ q.before (stamp m) = false
  objection : ∀ u, Compare.A.objection small = some u ↔
    Compare.A.objection e = some u ∧ q.before u = false
  letter : ∀ z, Compare.A.letter t small = some z ↔
    Compare.A.letter t e = some z ∧ q.before z.2 = false

theorem truncate {h g : History} {q : Moment} (port : PortionAt h g q)
    (c : Timeline.Canonical h) (cg : Timeline.Canonical g)
    (ok : Links h.terms (events h)) (early : Links h.terms (events g)) :
    Truncated h.terms (events h) (events g) q := by
  refine ⟨?_,?_,?_,?_⟩
  · exact cut_source port Transfer.pactOf Pact.src
      (fun x a f => ⟨Or.inl (by rw [f];simp),((pact_src _ _).mp f).1⟩)
  · apply cut_source port Transfer.consentOf id
    intro x m f
    refine ⟨Or.inr (Or.inl (by rw [f];simp)),?_⟩
    cases t : x.fact <;> simp [Transfer.consentOf,t] at f
    exact f.symm
  · have part := cut_source port Transfer.declineOf Decline.src
      (fun x a f => ⟨Or.inr (Or.inr (Or.inl (by rw [f];simp))),((Transfer.declineIff _ _).mp f).1⟩)
    intro u
    rw [refusal_iff _ _ early,refusal_iff _ _ ok]
    constructor
    · rintro ⟨v,m,e,rfl⟩
      obtain ⟨large,time⟩ := (part v).mp m
      exact ⟨⟨v,large,e,rfl⟩,time⟩
    rintro ⟨⟨v,m,e,rfl⟩,time⟩
    exact ⟨v,(part v).mpr ⟨m,time⟩,e,rfl⟩
  · have sent := cut_source port Transfer.dispatchOf Dispatch.src
      (fun x a f => ⟨Or.inr (Or.inr (Or.inr (Or.inl (by rw [f];simp)))),((Transfer.dispatchIff _ _).mp f).1⟩)
    have got := cut_source port Transfer.receiptOf Receipt.src
      (fun x a f => ⟨Or.inr (Or.inr (Or.inr (Or.inr (by rw [f];simp)))),((Transfer.receiptIff _ _).mp f).1⟩)
    intro z
    rw [letter_iff _ g cg early,letter_iff _ h c ok]
    constructor
    · rintro ⟨d,md,who,r,mr,key,rfl⟩
      obtain ⟨large,time⟩ := (got r).mp mr
      exact ⟨⟨d,((sent d).mp md).1,who,r,large,key,rfl⟩,time⟩
    rintro ⟨⟨d,md,who,r,mr,key,rfl⟩,time⟩
    have order := reverse_stamp ((window _ c _ (current c)).related d md r mr key)
    have late : q.before (stamp d.src) = false := by
      change q.before (stamp r.src) = false at time
      simp [Moment.before] at order time ⊢;omega
    exact ⟨d,(sent d).mpr ⟨md,late⟩,who,r,(got r).mpr ⟨mr,time⟩,key,rfl⟩

private theorem early_special {t : Terms} {a : Pact} {q through : Moment}
    {e small : Evidence} (cut : Truncated t e small q)
    (w : Window t e through) (g : Links t e) (single : e.pacts = [a])
    (known : through.before q = false) (active : q.before (stamp a.src) = false) :
    let run := fun through e => (special t a.src.id (clause a.subsidiary a.offered)
      (stamp a.src) through (objection e)).run q
    run through e = run q small := by
  have real : clause a.subsidiary a.offered ≠ .assumptionOrSurety := by
    unfold clause; split <;> simp; split <;> simp
  have legal := (decline_sync w g single).1
  have seen : ∀ u, objection small = some u →
      u.before (stamp a.src) = false ∧ q.before u = false :=
    fun u h => ⟨(legal u ((cut.objection u).mp h).1).1,((cut.objection u).mp h).2⟩
  intro run
  dsimp only [run]
  rw [special_decision _ w.dist _ _ real _ _ _ _ (before_self _) active seen]
  cases v : objection e with
  | none =>
    have no : objection small = none := Option.eq_of_eq_some (fun u => by rw [cut.objection,v];simp)
    rw [no]
    exact special_decision _ w.dist _ _ real _ _ _ none known active (by simp)
  | some u =>
    have legal' := legal u v
    cases vis : q.before u with
    | false =>
      rw [(cut.objection u).mpr ⟨v,vis⟩]
      exact special_decision _ w.dist _ _ real _ _ _ (some u) known active
        (by intro x eq;cases eq;exact ⟨legal'.1,vis⟩)
    | true =>
      have no : objection small = none := Option.eq_of_eq_some
        (fun x => by rw [cut.objection,v];simp;intro h;rw [← h,vis])
      rw [no]
      exact refusal_late _ w.dist _ _ real _ _ _ u known active legal'.1 vis

private theorem early_ordinary {t : Terms} {a : Pact} {q through : Moment}
    {e small : Evidence} (cut : Truncated t e small q)
    (w : Window t e through) (g : Links t e) (gs : Links t small) (single : e.pacts = [a])
    (known : through.before q = false) (active : q.before (stamp a.src) = false)
    (prior : ∀ m ∈ e.consents, m.precedes a.src = true) :
    let run := fun through e => (ordinary t a.src.id (stamp a.src)
      through e.consents.head? (letter t e)).run q
    run through e = run q small := by
  have consent : small.consents.head? = e.consents.head? := by
    apply Option.eq_of_eq_some
    intro m
    constructor
    · exact fun hit => uniqueHead g.oneC (((cut.consent m).mp (hdMem hit)).1)
    intro hit
    have eq := reverse_stamp (prior m (hdMem hit))
    exact uniqueHead gs.oneC ((cut.consent m).mpr ⟨hdMem hit,
      by simp [Moment.before] at active eq ⊢;omega⟩)
  have early : ∀ u, e.consents.head? = some u → (stamp u).before (stamp a.src) = true :=
    fun u h => (stamp_order _ _).trans (prior u (hdMem h))
  have seq := (letter_sync w g single).1
  have seen : ∀ z, letter t small = some z →
      z.1.before (stamp a.src) = false ∧ z.2.before z.1 = false ∧ q.before z.2 = false := by
    intro z hit
    obtain ⟨big,time⟩ := (cut.letter z).mp hit
    exact ⟨(seq z big).1,(seq z big).2.1,time⟩
  intro run
  dsimp only [run]
  rw [consent,ordinary_decision _ w.dist _ _ _ _ _ _ (before_self _) active early seen]
  cases l : letter t e with
  | none =>
    have no : letter t small = none := Option.eq_of_eq_some (fun u => by rw [cut.letter,l];simp)
    rw [no]
    exact ordinary_decision _ w.dist _ _ _ _ _ _ known active early (by simp)
  | some z =>
    obtain ⟨s,r,pr⟩ := seq z l
    cases time : q.before z.2 with
    | false =>
      rw [(cut.letter z).mpr ⟨l,time⟩]
      exact ordinary_decision _ w.dist _ _ _ _ _ _ known active early
        (by intro x eq;cases eq;exact ⟨s,r,time⟩)
    | true =>
      have no : letter t small = none := Option.eq_of_eq_some
        (fun x => by rw [cut.letter,l];simp;intro h;rw [← h,time])
      rw [no]
      exact receipt_late _ w.dist _ _ _ _ _ _ known active early s r pr time


private theorem short_none {xs : List Pact} (no : ∀ a ∈ xs, False) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a as => exact False.elim (no a (.head ..))

theorem fixed_dossier {t : Terms} {q through : Moment}
    {e small : Evidence} (cut : Truncated t e small q)
    (w : Window t e through) (g : Links t e) (gs : Links t small)
    (known : through.before q = false) {p : Rules} (rep : Represented p e) :
    (encode t e through).run q = (encode t small q).run q := by
  rcases one _ g.oneA with no | ⟨a,single⟩
  · have missing : small.pacts = [] := short_none (by simp [cut.pact,no])
    simp [encode,no,missing,none_decision t w.dist _ _ known,
      none_decision t w.dist q q (before_self _)]
  have member : a ∈ e.pacts := by rw [single]; exact .head ..
  cases active : q.before (stamp a.src) with
  | true =>
    have missing : small.pacts = [] := short_none (by simp [cut.pact,single,active])
    have early : (encode t e through).run q = .ok {finding := .notAgreed} := by
      obtain ⟨_,_,k,d,n,f⟩ := ref_fields t e through
      obtain ⟨_,_,assent,_⟩ := agreement_fields t e through a (by rw [single];rfl)
      apply pending _ _ _ _ _ _ _ assent active
      · rw [d,k];exact Ne.symm w.dist.1
      · rw [d,n];exact w.dist.2.2.2.1
      · rw [k,n];exact w.dist.2.1
      · rw [f];exact known
    rw [early]
    simp [encode,missing,none_decision t w.dist q q (before_self _)]
  | false =>
    have same := uniqueHead gs.oneA ((cut.pact a).mpr ⟨member,active⟩)
    unfold encode
    rw [same,single]
    simp only [List.head?]
    have code := rep a member
    cases route : a.route with
    | creditorAndIncoming => exact early_special cut w g single known active
    | originalAndIncoming =>
      rw [route] at code
      exact early_ordinary cut w g gs single known active (fun m h => (code.2.2 m h).1)

private theorem later_neq {h : History} (c : Timeline.Canonical h) {l r : List Event}
    {e x : Event} (row : h.events = l ++ e :: r) (m : x ∈ h.events) (diff : x ≠ e) :
    atEvent x ≠ atEvent e := by
  intro eq
  have ne {x y : Event} (same : atEvent x = atEvent y) (lt : before x y = true) : False := by
    rw [← event_order,same,before_self] at lt
    contradiction
  rw [row] at m
  have parts (l : List Event) (mm : x ∈ l ++ e :: r) : x ∈ l ∨ x ∈ e :: r := by
    induction l with
    | nil => exact Or.inr mm
    | cons a l ih =>
      rcases List.mem_cons.mp mm with h | h
      · exact Or.inl (List.mem_cons.mpr (Or.inl h))
      exact (ih h).imp (List.mem_cons_of_mem a) id
  rcases parts _ m with pre | post
  · exact ne eq ((c.valid.atRow _ _ _ row).ordered x pre)
  obtain after := (List.mem_cons.mp post).resolve_left diff
  obtain ⟨left,right,more⟩ := split_mem after
  have g := c.valid.atRow (l ++ e :: left) x right (by rw [row,more,List.append_assoc];rfl)
  exact ne eq.symm (g.ordered _ (List.mem_append_of_mem_right _ (.head ..)))

theorem payment_irrelevant {e : Event}
    (money : (∃ x y w n, e.fact = .paid x y w n) ∨ (∃ x n, e.fact = .offsetApplied x n)) :
    ¬ Relevant e := by
  rcases money with ⟨_,_,_,_,eq⟩ | ⟨_,_,eq⟩ <;>
    simp [Relevant,Transfer.pactOf,Transfer.declineOf,Transfer.dispatchOf,Transfer.receiptOf,
      Transfer.consentOf,eq]

theorem row_portion {h : History} (c : Timeline.Canonical h)
    {l r : List Event} {e : Event} (row : h.events = l ++ e :: r)
    (started : e.fact ≠ .opened) (neutral : ¬ Relevant e) :
    PortionAt h (prior h e) (atEvent e) := by
  obtain ⟨early,can,_,scope⟩ := prefix_cut c row started
  intro x rel
  rw [visible_all can,visible_all c]
  have prev : x ∈ (prior h e).events → x ∈ h.events := by
    rw [early,row]; exact List.mem_append_of_mem_left _
  have different : x ≠ e := by intro eq; rw [eq] at rel; exact neutral rel
  have same (m : x ∈ h.events) :
      (justBefore e).before (atEvent x) = false ↔ (atEvent e).before (atEvent x) = false := by
    have notSame := mt (event_injective x e).mpr (later_neq c row m different)
    rw [strict_cut,event_order]
    simp [before,Day] at notSame ⊢;omega
  exact ⟨fun m => ⟨prev m,(same (prev m)).mp ((scope x (prev m)).mp m)⟩,
    fun ⟨m,t⟩ => (scope x m).mpr ((same m).mpr t)⟩



theorem decision_at_row {h : History} (c : Timeline.Canonical h) {p : Rules}
    (full : (events h).error? h.terms = none) (rep : Represented p (events h))
    {l r : List Event} {e : Event} (row : h.events = l ++ e :: r)
    (started : e.fact ≠ .opened) (neutral : ¬ Relevant e)
    (clean : (events (prior h e)).error? h.terms = none) :
    let x := encodeOld h (close h)
    x.a.decide x.f (atEvent e) (close h) = runOld (prior h e) (atEvent e) := by
  intro x
  have eM : e ∈ h.events := by rw [row];exact List.mem_append_of_mem_right _ (.head ..)
  have truncated := truncate (row_portion c row started neutral) c
    (prefix_cut c row started).2.1 (links _ _ full) (links _ _ clean)
  have f := fixed_dossier truncated (window _ c _ (current c)) (links _ _ full) (links _ _ clean)
    (current c e eM) rep
  unfold Dossier.run at f
  rw [(ref_fields _ _ _).2.2.2.2.2] at f
  exact f

theorem fixed_row_view {h : History} (c : Timeline.Canonical h) {p : Rules}
    (full : (events h).error? h.terms = none) (rep : Represented p (events h))
    {l r : List Event} {e : Event} (row : h.events = l ++ e :: r)
    (started : e.fact ≠ .opened) (neutral : ¬ Relevant e)
    (clean : (events (prior h e)).error? h.terms = none)
    (law : Domain h.terms p (events (prior h e))) :
    let x := encodeOld h (close h)
    let g := prior h e
    ∃ d, x.a.decide x.f (atEvent e) (close h) = .ok d ∧
      oldView (encodeOld g (atEvent e)) (events g) d = zView (debt g p) := by
  intro x g
  have can : Timeline.Canonical g := (prefix_cut c row started).2.1
  have seen : ∀ y ∈ g.events, (atEvent e).before (atEvent y) = false := by
    intro y mem
    have pre := (prefix_cut c row started).2.2.1 y mem
    simp [Moment.before,justBefore,atEvent,Transfer.mark,stamp,Day] at pre ⊢
    omega
  obtain ⟨d,result,cmp⟩ := compare_index (window g can (atEvent e) seen) clean p g.asOf law.1
  exact ⟨d,(decision_at_row c full rep row started neutral clean).trans result,cmp.2.2.2.mpr law.2⟩

end Compare.A
