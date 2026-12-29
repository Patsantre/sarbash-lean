import Dogma.RefundDoubt
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

namespace Dogma.RefundDoubt
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)




inductive Inclusion where
  | absent | authorized | unresolved | denied
  deriving Repr, DecidableEq

def Case.side (c : Case) (q : Question) :=
  c.sheet.book.answer.receipts.filter (fun m => m.source == q.discharge)

def Case.inclusion (c : Case) (q : Question) : Inclusion :=
  if (c.side q).isEmpty then .absent else
  match c.sheet.stamp with
  | .certified => .authorized
  | .conditional _ .unknown => .unresolved
  | .conditional _ _ => .denied

def Case.finding (c : Case) (s : Packet) (q : Question) :=
  outcome s q (digest s.asOf c.mail) c.costs



structure Expense where
  source : EventId
  face : Nat
  paid : Nat
  left : Nat
  row : SecondLook.Row
  deriving Repr, DecidableEq

def Case.line (c : Case) (s : Packet) (q : Question) (x : Cell) : Expense :=
  let h := x.history
  ⟨h.e.claim.source,h.e.claim.limit,h.actual.paid,h.e.claim.limit - h.actual.paid,
    SecondLook.pack c.sheet s q c.mail x⟩

structure Statement where
  side : List Model.Recourse
  transferred : Nat
  reservedLeft : Nat
  inclusion : Inclusion
  common : List Path
  expenses : List Expense
  deriving Repr, DecidableEq

def showCase (i : Request) (s : Packet) (q : Question) (c : Case) : Statement :=
  ⟨c.side q,Separate.cash i q.discharge .refund,Separate.remainder i c.sheet.book q.discharge,
    c.inclusion q,(c.finding s q).common,c.costs.map (c.line s q)⟩

def statements (v i s q) := (inspect v i s q).cases.map (showCase i s q)

theorem statements_iff (v i s q y) :
    y ∈ statements v i s q ↔ ∃ c, Fits v i s q c ∧ showCase i s q c = y := by
  simp only [statements,List.mem_map,inspect_iff]

variable {v : Bases.Reading} {i : Request} {s : Packet} {q : Question} {c : Case}

namespace Fits
variable (h : Fits v i s q c)

theorem facts :
    c.sheet.book.answer.events = Life.visible i.input.story.raw ∧
    c.sheet.book.answer.receipts = (returns i.input).bind (marks i.input.story.rules) ∧
    c.sheet.book.documents.map Integrated.Entry.document = i.visibleDocs := by
  refine ⟨?_,?_,SecondLook.papers (SecondLook.primary h.ready)⟩ <;>
    have r := h.ready.2.1 <;> cases e : c.sheet.stamp <;> rw [e] at r
  · exact (Revision.accepted r.1.primary).2.2.2.1
  · obtain ⟨_,_,_,_,_,_,eq,_⟩ := r
    rw [eq]; rfl
  · exact ProposalCheck.receipt_list r.1.primary
  · obtain ⟨_,_,_,_,_,_,eq,_⟩ := r
    rw [eq]; rfl

theorem strict_iff :
    Integrated.evaluate i strict = .ok c.sheet.book ↔ c.sheet.stamp = .certified := by
  have r := h.ready.2.1
  cases e : c.sheet.stamp <;> rw [e] at r
  · exact iff_of_true (Integrated.graph.mpr r) rfl
  · simp [r.2.1]

theorem side_iff (m : Model.Recourse) :
    m ∈ c.side q ↔ m ∈ c.sheet.book.answer.receipts ∧ m.source = q.discharge ∧
      m.path = .refund ∧ ∀ x ∈ c.costs, x.history.e.claim.source ≠ m.source := by
  rw [Case.side,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨z,k⟩
    obtain ⟨_,_,_,_,a⟩ := h.all _ z
    simp only [Authority,if_pos k] at a
    exact ⟨z,k,a.1,a.2.1⟩
  · exact fun a => ⟨a.1,a.2.1⟩

theorem distinct {m : Model.Recourse} (j : m ∈ c.side q)
    {x : Cell} (u : x ∈ c.costs) {t : Model.Recourse} (k : t ∈ x.history.actual.payments) :
    m.source ≠ t.source ∧ m.payment ≠ t.payment := by
  obtain ⟨a,_,_,diff⟩ := (h.side_iff _).mp j
  obtain ⟨e,_,mark,_⟩ := h.all _ a
  have key : m.payment = e.id := by
    have hit : m ∈ marks i.input.story.rules e := by simp [mark]
    exact (beq_iff_eq ..).mp (List.mem_filter.mp hit).2
  obtain ⟨_,_,_,_,_,each⟩ := Bases.source _ _ _ _ _ _ h.series
  obtain ⟨_,_,src⟩ := each x u
  obtain ⟨id,_,unique⟩ := Bases.actual h.ready.2.1 src t k
  have ne : m.source ≠ t.source := by rw [id]; exact Ne.symm (diff x u)
  refine ⟨ne,fun eq => ?_⟩
  rw [←eq,key] at unique
  exact ne (congrArg Model.Recourse.source (List.cons.inj (mark.symm.trans unique)).1)

theorem authority {m : Model.Recourse} (j : m ∈ c.side q) :
    (c.sheet.stamp = .certified ∧ status i c.sheet = .supported ∧
      Separate.PersonalReturn i c.sheet.book q c.costs m) ∨
    (∃ n w, c.sheet.stamp = .conditional n w ∧ (w = .unknown ∨ w = .excluded) ∧
      w = status i c.sheet ∧
      Integrated.evaluate i strict = .error (.history (.primary (.recovery n (.condition w)))) ∧
      ¬ Separate.PersonalReturn i c.sheet.book q c.costs m) := by
  obtain ⟨b,src,kind,diff⟩ := (h.side_iff _).mp j
  obtain ⟨e,k,t,_,u⟩ := h.all _ b
  simp only [Authority,if_pos src] at u
  have a := h.range
  have r := h.ready.2.1
  cases g : c.sheet.stamp with
  | certified =>
    rw [g] at u
    exact .inl ⟨rfl,u.2.2.1,src,kind,diff,e,k,t,u.2.2.2⟩
  | conditional n w =>
    rw [g] at r
    rw [Scope,g] at a
    refine .inr ⟨n,w,rfl,a.2.1,a.2.2.1,r.2.1,fun p => ?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ok⟩ := Separate.authorized h.ready p
    have bad : w = .supported := a.2.2.1.trans ok
    rcases a.2.1 with e|e <;> rw [e] at bad <;> contradiction

theorem inclusion_iff (m : Model.Recourse) (j : m ∈ c.side q) :
    (c.inclusion q = .authorized ↔ status i c.sheet = .supported) ∧
    (c.inclusion q = .unresolved ↔ status i c.sheet = .unknown) ∧
    (c.inclusion q = .denied ↔ status i c.sheet = .excluded) := by
  have nonempty : (c.side q).isEmpty = false := by
    cases e : c.side q with
    | nil => rw [e] at j; contradiction
    | cons => rfl
  rcases h.authority j with ⟨g,t,_⟩|⟨n,w,g,a,t,_⟩
  · simp [Case.inclusion,nonempty,g,t]
  · rcases a with rfl|rfl <;> simp [Case.inclusion,nonempty,g,←t]


theorem publication_iff :
    Separate.Published v i s q c.sheet c.mail (c.finding s q) ↔
      Integrated.evaluate i strict = .ok c.sheet.book := by
  rw [h.strict_iff,Separate.criterion]
  have a := h.range
  cases g : c.sheet.stamp with
  | certified =>
    obtain ⟨u,r,w⟩ := h.ready
    have ready : Ready v i s q c.sheet := by
      refine ⟨u,?_,w⟩
      rw [g] at r ⊢
      exact r
    exact iff_of_true ⟨ready,h.whole,h.letters,h.series,
      by rw [Separate.Explained,g]; trivial,rfl,h.plan⟩ rfl
  | conditional n w =>
    rw [Scope,g] at a
    let m := Model.Recourse.mk n q.discharge .refund
    have j : m ∈ c.side q := List.mem_filter.mpr ⟨a.2.2.2,by simp [m]⟩
    constructor
    · rintro ⟨_,_,_,_,covered,_⟩
      rw [Separate.Explained,g] at covered
      rcases covered m a.2.2.2 with ⟨x,t,k⟩|p
      · exact False.elim ((h.distinct j t k).1 rfl)
      · rcases h.authority j with ⟨e,_⟩|⟨_,_,_,_,_,_,no⟩
        · rw [g] at e; contradiction
        · exact False.elim (no p)
    · nofun

theorem bound (j : EventId) (p : Path) :
    Separate.cash i j p ≤ capacity c.sheet.book.answer.principal j := by
  have t := Separate.accountBound h.ready.2.1 j p
  exact Nat.le_trans t.2.1 t.1

theorem overStops (j : EventId) (p : Path)
    (over : capacity c.sheet.book.answer.principal j < Separate.cash i j p) : False :=
  Nat.not_lt_of_le (h.bound j p) over

theorem valid {x : Cell} (j : x ∈ c.costs) :
    Valid v s q (digest s.asOf c.mail) x := by
  obtain ⟨_,_,_,all⟩ := h.series
  exact localValid _ _ _ _ _ all x j



theorem supports : ∃ pick, Integrated.Supports c.sheet.book.answer pick := by
  let a := c.sheet.book.answer
  refine ⟨fun j => confirmed a.principal a.evidence j <|> (a.accounts j).chosen,?_,?_⟩
  · intro j t k
    change (confirmed a.principal a.evidence j <|> (a.accounts j).chosen) = _
    change confirmed a.principal a.evidence j = _ at k
    rw [k]; rfl
  · intro xs ys cut m t
    have mem : m ∈ c.sheet.book.answer.receipts := cut ▸ List.mem_append_of_mem_left ys t
    have lock : (a.accounts m.source).chosen = some m.path ∧
        ∀ p, confirmed a.principal a.evidence m.source = some p → p = m.path := by
      have r := h.ready.2.1
      cases g : c.sheet.stamp <;> rw [g] at r
      · exact ProposalCheck.receipt_locks r.1.primary mem
      · obtain ⟨_,_,b,d,_,posted,eq,safe⟩ := r
        rw [h.facts.2.1] at mem
        obtain ⟨e,j,u⟩ := Dogma.Joint.collect.mp mem
        dsimp only [a]
        rw [eq]
        refine ⟨(Bases.singleMark posted _ j _ u).2.1,?_⟩
        have empty := safe.1
        intro p
        change confirmed b i.input.evidence m.source = some p → _
        have z : i.input.evidence.select m.source .excess = none := by
          change ProposalCheck.select i.base.offers _ _ = _
          rw [empty]; rfl
        simp [confirmed,proposal,z,Except.toOption]
    change (confirmed a.principal a.evidence m.source <|> (a.accounts m.source).chosen) = _
    cases u : confirmed a.principal a.evidence m.source with
    | none => exact lock.1
    | some p => exact congrArg some (lock.2 p u)



theorem accounts :
    ∃ π pick, PlanCheck.Compatible c.sheet.book.answer π ∧
      PlanCheck.Across i.input c.sheet.book.answer π ∧ Integrated.Supports c.sheet.book.answer pick ∧
      (showCase i s q c).transferred + (showCase i s q c).reservedLeft =
        capacity c.sheet.book.answer.principal q.discharge ∧
      Series.nowPaid (c.costs.map previousRow) ≤ Series.limits (c.costs.map previousRow) ∧
      (∀ x ∈ c.costs, ∀ y ∈ c.costs, ∀ m ∈ x.history.actual.payments,
        ∀ n ∈ y.history.actual.payments,
        (m.payment = n.payment → x = y ∧ m = n) ∧ (q.unit = .together → m.path = n.path)) ∧
      ∀ a ∈ (showCase i s q c).expenses,
        a.paid + a.left = a.face ∧
        (a.row.detail.received.fromCreditor = 0 ∨ a.row.detail.received.fromDebtor = 0) ∧
        (∀ d, d ∈ a.row.papers.map Integrated.Entry.document ↔
          d ∈ i.visibleDocs ∧ d.filing.source = a.source) ∧
        (∀ e ∈ a.row.papers, SecondLook.ValidForm c.sheet.book a.source e) := by
  obtain ⟨π,ok,across⟩ := h.plan
  obtain ⟨_,_,_,joint⟩ := h.series
  obtain ⟨pick,paid⟩ := h.supports
  refine ⟨π,pick,ok,across,paid,Separate.identity h.ready.2.1 _,Bases.budget joint,?_,?_⟩
  · intro x b y d m j n k
    obtain ⟨_,_,_,_,_,each⟩ := Bases.source _ _ _ _ _ _ h.series
    obtain ⟨_,_,px⟩ := each x b
    obtain ⟨_,_,py⟩ := each y d
    obtain ⟨sx,lx,ux⟩ := Bases.actual h.ready.2.1 px m j
    obtain ⟨sy,ly,uy⟩ := Bases.actual h.ready.2.1 py n k
    constructor
    · intro same
      rw [same,uy] at ux
      have eq := (List.cons.inj ux).1.symm
      exact ⟨Bases.oneID h.series b d (sx.symm.trans (eq ▸ sy : m.source = _)),eq⟩
    · exact fun u => Bases.oneChoice joint u b d (bindingPayment _ _ _ lx j)
        (bindingPayment _ _ _ ly k)
  · intro a member
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp member
    obtain ⟨le,one⟩ := once (h.valid j)
    obtain ⟨_,_,_,_,_,each⟩ := Bases.source _ _ _ _ _ _ h.series
    obtain ⟨_,_,p⟩ := each x j
    have src := Pair.matchSource _ _ _ p
    have eq : x.history.e.second.id = x.history.e.claim.source :=
      src.2.1.trans src.2.2.1.symm
    have primary := SecondLook.primary h.ready
    refine ⟨Nat.add_sub_of_le le,one,?_,?_⟩
    · change ∀ d, d ∈ (SecondLook.writings _ x.history.e.second.id).map _ ↔ _
      rw [eq]
      exact SecondLook.complete primary _
    · change ∀ e ∈ SecondLook.writings _ x.history.e.second.id, _
      rw [eq]
      exact fun _ m => SecondLook.formOf primary m

end Fits
end Dogma.RefundDoubt
