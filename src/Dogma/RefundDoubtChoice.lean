import Dogma.RefundDoubtLedger
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

namespace Dogma.RefundDoubt
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)




def group (q : Question) (c : Case) (x : Cell) :=
  if q.unit = .together then c.costs else [x]

def routes (s : Packet) (q : Question) (c : Case) (x : Cell) :=
  ways s q (digest s.asOf c.mail) (group q c x)

def Entitled (v : Bases.Reading) (s : Packet) (q : Question) (ys : List Rated)
    (x : Cell) (p : Path) :=
  (∀ t, x.history.pick q.plan.election = some t → t = p) ∧
  ((p = .refund ∧ x.facts.noRetention = true ∧
       (q.basis ≠ .both ∨ Breach s ys q.plan.notice.trigger)) ∨
   (p = .repeatRegress ∧ ((v = .separate ∨ x.facts.noRetention = true) ∧
       Grounds.Independent q.plan.notice x.facts) ∧
       (q.basis = .atExpense ∨ Breach s ys q.plan.notice.trigger)))

variable {v : Bases.Reading} {i : Request} {s : Packet} {q : Question} {c : Case}
  {x : Cell}

theorem grouped (q) (j : x ∈ c.costs) :
    x ∈ group q c x ∧ ∀ y ∈ group q c x, y ∈ c.costs := by
  unfold group
  split <;> simp [j]

theorem route_iff (h : Fits v i s q c) (j : x ∈ c.costs) (p : Path) :
    p ∈ routes s q c x ↔ ∀ y ∈ group q c x, Entitled v s q c.mail y p := by
  obtain ⟨a,b⟩ := grouped q j
  have ne : group q c x ≠ [] := fun e => by rw [e] at a; contradiction
  rw [routes,ways_iff,and_iff_right ne]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro m
  obtain ⟨r,t⟩ := criteria h.letters (h.valid (b y m))
  unfold Can Entitled
  rw [r,t]

theorem free_iff (h : Fits v i s q c) (j : x ∈ c.costs) (a : q.basis = .both) :
    (.refund ∈ routes s q c x ∧ .repeatRegress ∈ routes s q c x) ↔
      Breach s c.mail q.plan.notice.trigger ∧
      ∀ y ∈ group q c x, y.history.pick q.plan.election = none ∧
        y.facts.noRetention = true ∧ Grounds.Independent q.plan.notice y.facts := by
  rw [route_iff h j,route_iff h j]
  simp only [Entitled,a,ne_eq,not_true_eq_false,false_or,true_and,or_false,
    show Path.refund = .repeatRegress ↔ False from by decide,
    show Path.repeatRegress = .refund ↔ False from by decide,
    show Basis.both = .atExpense ↔ False from by decide,false_and]
  constructor
  · rintro ⟨k,d⟩
    refine ⟨(k _ (grouped q j).1).2.2,?_⟩
    intro y m
    refine ⟨?_,(k y m).2.1,(d y m).2.1.2⟩
    cases e : y.history.pick q.plan.election with
    | none => rfl
    | some p =>
      have eq := ((k y m).1 _ e).symm.trans ((d y m).1 _ e)
      contradiction
  · rintro ⟨b,f⟩
    constructor <;> intro y m <;> obtain ⟨p,n,d⟩ := f y m <;> simp [p,n,d,b]

theorem paidLocks (h : Fits v i s q c) (j : x ∈ c.costs)
    {m : Model.Recourse} (k : m ∈ x.history.actual.payments) :
    x.history.pick q.plan.election = some m.path ∧
    ∀ p ∈ routes s q c x, p = m.path := by
  obtain ⟨_,_,_,_,_,each⟩ := Bases.source _ _ _ _ _ _ h.series
  obtain ⟨_,_,a⟩ := each x j
  have picked := bindingPayment _ q.plan.election _ (Bases.actual h.ready.2.1 a m k).2.1 k
  exact ⟨picked,fun p r => (((route_iff h j p).mp r x (grouped q j).1).1 _ picked).symm⟩



structure Position where
  source : EventId
  face : Nat
  elected : Option Path
  paid : Nat
  left : Nat
  refund : Bool
  regress : Bool
  deriving Repr, DecidableEq

def position (s : Packet) (q : Question) (c : Case) (x : Cell) : Position :=
  let y := Case.line c s q x
  ⟨y.source,y.face,y.row.detail.selected,y.paid,y.left,
    decide (.refund ∈ routes s q c x),decide (.repeatRegress ∈ routes s q c x)⟩

def Matches (v : Bases.Reading) (s : Packet) (q : Question) (c : Case)
    (x : Cell) (a : Position) :=
  a.source = x.history.e.claim.source ∧ a.face = x.history.e.claim.limit ∧
  a.elected = x.history.pick q.plan.election ∧ a.paid = x.history.actual.paid ∧
  a.paid + a.left = a.face ∧
  (a.refund = true ↔ ∀ y ∈ group q c x, Entitled v s q c.mail y .refund) ∧
  (a.regress = true ↔ ∀ y ∈ group q c x, Entitled v s q c.mail y .repeatRegress)

theorem position_iff (h : Fits v i s q c) (j : x ∈ c.costs) (a : Position) :
    position s q c x = a ↔ Matches v s q c x a := by
  have le := (once (h.valid j)).1
  rw [Matches,← route_iff h j,← route_iff h j]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,Nat.add_sub_of_le le,by simp [position],by simp [position]⟩
  · obtain ⟨k,n,t,u,r,g,b⟩ := a
    dsimp only
    rintro ⟨rfl,rfl,rfl,rfl,e,f,w⟩
    have l : x.history.e.claim.limit - x.history.actual.paid = r := by
      rw [←e,Nat.add_sub_cancel_left]
    have k1 : decide (.refund ∈ routes s q c x) = g :=
      Bool.eq_iff_iff.mpr (by simpa using f.symm)
    have k2 : decide (.repeatRegress ∈ routes s q c x) = b :=
      Bool.eq_iff_iff.mpr (by simpa using w.symm)
    simp only [position,k1,k2,Case.line,l]
    rfl





theorem transport {k : Request} {d : Case} (h : Fits v i s q c) (b : Fits v k s q d)
    (mail : c.mail = d.mail)
    (same : Series.inspect c.sheet.book (form q (digest s.asOf c.mail)) =
      Series.inspect d.sheet.book (form q (digest s.asOf d.mail))) :
    Fits v k s q ⟨d.sheet,c.mail,c.costs⟩ ∧
    ∀ x, position s q ⟨d.sheet,c.mail,c.costs⟩ x = position s q c x := by
  obtain ⟨t,hl,vl,j⟩ := h.series
  obtain ⟨u,hr,vr,_⟩ := b.series
  have eq : c.costs.map Cell.history = d.costs.map Cell.history :=
    vl.trans ((Except.ok.inj (hl.symm.trans (same.trans hr))).trans vr.symm)
  refine ⟨⟨b.ready,b.whole,h.letters,⟨t,?_,vl,j⟩,b.plan,b.range,?_⟩,fun _ => rfl⟩
  · dsimp only
    rw [mail,←same,hl]
  · intro m p
    obtain ⟨e,f,r,z,a⟩ := b.all m p
    refine ⟨e,f,r,z,?_⟩
    simp only [Authority] at a ⊢
    split at a
    · next src =>
      rw [if_pos src]
      refine ⟨a.1,?_,a.2.2⟩
      intro y my
      have t := (List.mem_map (f:=Cell.history)).mpr ⟨y,my,rfl⟩
      rw [eq] at t
      obtain ⟨w,k,ew⟩ := List.mem_map.mp t
      rw [←ew]
      exact a.2.1 w k
    · next src =>
      rw [if_neg src]
      obtain ⟨⟨y,my,yh⟩,ok⟩ := a
      have t := (List.mem_map (f:=Cell.history)).mpr ⟨y,my,rfl⟩
      rw [←eq] at t
      obtain ⟨w,k,ew⟩ := List.mem_map.mp t
      exact ⟨⟨w,k,by rw [ew]; exact yh⟩,ok⟩



theorem excessStops {a : Model.Answer}
    (run : Model.evaluate (principalInput i.input.story) = .ok a)
    (j : EventId) (p : Path) (over : capacity a j < Separate.cash i j p) :
    (inspect v i s q).cases = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t mem
  have u := (inspect_iff ..).mp mem
  have eq := Except.ok.inj (run.symm.trans (SecondLook.primary u.ready).established)
  exact u.overStops j p (eq ▸ over)




structure Gap where
  atIndex : Nat
  row : Life.Event
  occurred : Dogma.Evidence

def insert (i : Request) (q : Question) (g : Gap) : Request :=
  let a := i.base.story
  let es := a.raw.events
  let ms := a.rules.reimbursements
  let fresh := es.take g.atIndex ++ g.row :: es.drop g.atIndex
  let b := {a with
    raw := {a.raw with events := fresh}
    rules := {a.rules with reimbursements := ms ++ [⟨g.row.id,q.discharge,.refund⟩]}}
  {i with base := {i.base with story := b}}

def clear (i : Request) (g : Gap) :=
  let a := i.base.story
  g.row.debt == a.raw.terms.debt && decide (g.row.day ≤ a.raw.asOf) &&
  a.raw.events.all (fun e => e.id != g.row.id) &&
  a.rules.reimbursements.all (fun m => m.payment != g.row.id) &&
  i.payouts.all (fun p => p.id != g.row.id)

def versions (i : Request) (q : Question) : Option Gap → List Request
  | none => [i]
  | some g => if clear i g then
      g.occurred.options.map (fun b => if b then insert i q g else i) else []

theorem versions_iff (i q g k) :
    k ∈ versions i q (some g) ↔ clear i g = true ∧
      ((g.occurred.allows false = true ∧ k = i) ∨
       (g.occurred.allows true = true ∧ k = insert i q g)) := by
  cases h : clear i g <;> cases d : g.occurred <;>
    simp [versions,h,d,Evidence.options,Evidence.allows]

theorem preserves (i q g k) (m : k ∈ versions i q g) :
    k.documents = i.documents ∧ k.payouts = i.payouts ∧ k.base.facts = i.base.facts ∧
    (∀ e ∈ i.input.story.raw.events, e ∈ k.input.story.raw.events) ∧
    (∀ t ∈ i.input.story.rules.reimbursements, t ∈ k.input.story.rules.reimbursements) := by
  have same : ∀ i : Request, i.documents = i.documents ∧ i.payouts = i.payouts ∧
      i.base.facts = i.base.facts ∧ (∀ e ∈ i.input.story.raw.events, e ∈ i.input.story.raw.events) ∧
      ∀ t ∈ i.input.story.rules.reimbursements, t ∈ i.input.story.rules.reimbursements :=
    fun _ => ⟨rfl,rfl,rfl,fun _ p => p,fun _ p => p⟩
  cases g with
  | none => simp [versions] at m; subst k; exact same i
  | some g =>
    rcases ((versions_iff ..).mp m).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact same _
    refine ⟨rfl,rfl,rfl,?_,fun _ p => List.mem_append_of_mem_left _ p⟩
    intro e p
    let es := i.input.story.raw.events
    have eq := List.take_append_drop g.atIndex es
    change e ∈ es at p
    rw [←eq] at p
    have add (u w : List Life.Event) (j : e ∈ u ++ w) : e ∈ u ++ g.row :: w := by
      induction u with
      | nil => exact .tail _ j
      | cons a t ih =>
        rcases List.mem_cons.mp j with rfl|b
        · exact .head _
        · exact .tail _ (ih b)
    exact add _ _ p



def fill (i : Request) (j : EventId) (b : Bool) : Request :=
  let f := i.base.facts
  let gs (n : EventId) :=
    if n = j then (f.grounds j).map fun r =>
      {r with data := {r.data with refund := r.data.refund <|> some b}}
    else f.grounds n
  {i with base := {i.base with facts := {f with grounds := gs}}}

def readings (i : Request) (j : EventId) :=
  match i.base.facts.grounds j with
  | none => [i]
  | some r => if r.data.refund.isNone then [i,fill i j false,fill i j true] else [i]

theorem readings_iff (i j k) :
    k ∈ readings i j ↔ k = i ∨ ∃ r, i.base.facts.grounds j = some r ∧
      r.data.refund = none ∧ ∃ b, k = fill i j b := by
  cases e : i.base.facts.grounds j with
  | none => simp [readings,e]
  | some r =>
    have two (P : Bool → Prop) : (∃ b, P b) ↔ P false ∨ P true := by
      constructor
      · rintro ⟨b,j⟩; cases b <;> first | exact .inl j | exact .inr j
      · rintro (a|a)
        · exact ⟨_,a⟩
        · exact ⟨_,a⟩
    cases t : r.data.refund <;> simp [readings,e,t,two]

theorem onlyGround (i j k) (p : k ∈ readings i j) :
    k.input.story = i.input.story ∧ k.documents = i.documents ∧ k.payouts = i.payouts ∧
    k.base.offers = i.base.offers ∧ k.base.awareness = i.base.awareness ∧
    k.base.offsets = i.base.offsets ∧ k.base.facts.maturity = i.base.facts.maturity ∧
    (∀ n, n ≠ j → k.base.facts.grounds n = i.base.facts.grounds n) ∧
    (k = i ∨ ∃ r b, i.base.facts.grounds j = some r ∧ r.data.refund = none ∧
       k.base.facts.grounds j = some {r with data := {r.data with refund := some b}}) := by
  rcases (readings_iff ..).mp p with rfl|⟨r,t,g,b,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,.inl rfl⟩
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,.inr ⟨r,b,t,g,?_⟩⟩
  · intro n ne; simp [fill,ne]
  · simp [fill,t,g]

theorem exclusion (i : Request) (e : Life.Event)
    (x : i.input.evidence.status e .refund = .excluded) :
    readings i e.id = [i] := by
  have u : E.warrant (E.onIssue i.base.facts e).refund = .excluded := by
    change E.status (E.onIssue i.base.facts e) .refund = .excluded at x
    simpa [E.status,Path.pool,E.basis] using x
  cases g : i.base.facts.grounds e.id with
  | none => simp [readings,g]
  | some r =>
    cases t : r.data.refund with
    | some b => simp [readings,g,t]
    | none =>
      cases d : E.visibleAt (.throughRow e.day e.order) r <;>
        simp [E.onIssue,E.readAt,g,d,t,E.warrant] at u

def branches (i : Request) (q : Question) (g : Option Gap) :=
  (versions i q g).bind fun k => readings k q.discharge

theorem branches_iff (i q g k) :
    k ∈ branches i q g ↔ ∃ z ∈ versions i q g, k = z ∨
      ∃ r, z.base.facts.grounds q.discharge = some r ∧ r.data.refund = none ∧
        ∃ b, k = fill z q.discharge b := by
  simp only [branches,Dogma.Joint.collect,readings_iff]

theorem retained (i q g k) (h : k ∈ versions i q g) : k ∈ branches i q g :=
  (branches_iff ..).mpr ⟨k,h,.inl rfl⟩



def review (v i s q g) := (branches i q g).map fun k => inspect v k s q

def settledAt (v i s q g) (a : Position) :=
  let rs := review v i s q g
  !rs.isEmpty && rs.all fun r =>
    !r.cases.isEmpty && r.cases.all fun c => c.costs.any fun x => decide (position s q c x = a)

def Independent (v i s q g) (a : Position) :=
  (∃ k, k ∈ branches i q g) ∧
  ∀ k ∈ branches i q g, (∃ c, Fits v k s q c) ∧
    ∀ c, Fits v k s q c → ∃ x ∈ c.costs, Matches v s q c x a

theorem independent_iff (v i s q g a) :
    settledAt v i s q g a = true ↔ Independent v i s q g a := by
  have existsMem {α : Type} (xs : List α) : (!xs.isEmpty) = true ↔ ∃ y, y ∈ xs := by
    cases xs with
    | nil => simp [List.isEmpty]
    | cons y t => exact iff_of_true rfl ⟨y,.head _⟩
  simp only [settledAt,review,Bool.and_eq_true,existsMem,List.all_eq_true,List.any_eq_true,
    List.mem_map,inspect_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,k,m,rfl⟩,all⟩
    refine ⟨⟨k,m⟩,fun z b => ?_⟩
    have d := all _ ⟨z,b,rfl⟩
    obtain ⟨b,u⟩ := d.1
    refine ⟨⟨b,(inspect_iff ..).mp u⟩,fun t h => ?_⟩
    obtain ⟨x,j,e⟩ := d.2 _ ((inspect_iff ..).mpr h)
    exact ⟨x,j,(position_iff h j a).mp e⟩
  · rintro ⟨⟨k,m⟩,all⟩
    refine ⟨⟨_,k,m,rfl⟩,?_⟩
    rintro _ ⟨z,b,rfl⟩
    obtain ⟨⟨t,ht⟩,d⟩ := all z b
    refine ⟨⟨t,(inspect_iff ..).mpr ht⟩,?_⟩
    intro w hw
    have h := (inspect_iff ..).mp hw
    obtain ⟨x,j,p⟩ := d w h
    exact ⟨x,j,(position_iff h j a).mpr p⟩



def positions (v i s q g) (j : EventId) :=
  (review v i s q g).bind fun r => r.cases.bind fun c =>
    (c.costs.filter fun x => x.history.e.claim.source == j).map (position s q c)

theorem positions_iff (v i s q g j a) :
    a ∈ positions v i s q g j ↔ ∃ k ∈ branches i q g, ∃ c, Fits v k s q c ∧
      ∃ x ∈ c.costs, x.history.e.claim.source = j ∧ position s q c x = a := by
  simp only [positions,review,Dogma.Joint.collect,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨k,u,rfl⟩,z,m,y,⟨t,b⟩,rfl⟩
    exact ⟨k,u,z,(inspect_iff ..).mp m,y,t,b,rfl⟩
  · rintro ⟨k,u,z,m,y,t,b,rfl⟩
    exact ⟨_,⟨k,u,rfl⟩,z,(inspect_iff ..).mpr m,y,⟨t,b⟩,rfl⟩

def calculate (v : Bases.Reading) (i : Request) (s : Packet) (q : Question)
    (g : Option Gap) (j : EventId) : Option Position :=
  match positions v i s q g j with
  | [] => none
  | a :: _ => if settledAt v i s q g a then some a else none

theorem calculate_iff (v i s q g j a) :
    calculate v i s q g j = some a ↔ a.source = j ∧ Independent v i s q g a := by
  constructor
  · unfold calculate
    split
    · nofun
    · next b t e =>
      split
      · next done =>
        intro eq
        have eqa := Option.some.inj eq
        subst a
        obtain ⟨_,_,_,_,_,_,id,rfl⟩ :=
          (positions_iff ..).mp (show b ∈ positions v i s q g j by rw [e]; exact .head _)
        exact ⟨id,(independent_iff ..).mp done⟩
      · nofun
  · rintro ⟨id,f⟩
    obtain ⟨k,m⟩ := f.1
    obtain ⟨c,h⟩ := (f.2 k m).1
    obtain ⟨x,u,w⟩ := (f.2 k m).2 c h
    have mem := (positions_iff v i s q g j a).mpr
      ⟨k,m,c,h,x,u,w.1.symm.trans id,(position_iff h u _).mpr w⟩
    unfold calculate
    cases e : positions v i s q g j with
    | nil => rw [e] at mem; contradiction
    | cons b bs =>
      obtain ⟨r,t,d,p,y,l,bj,rfl⟩ :=
        (positions_iff ..).mp (show b ∈ positions v i s q g j by rw [e]; exact .head _)
      obtain ⟨z,n,o⟩ := (f.2 r t).2 d p
      have same := Bases.oneID p.series l n (bj.trans (id.symm.trans o.1))
      subst y
      simp only [(position_iff p n a).mpr o,(independent_iff ..).mpr f,if_true]

end Dogma.RefundDoubt
