import Dogma.PartialDefenceClaims
import Dogma.AmountBridge




set_option autoImplicit false

namespace Dogma.Foreign.PartialDefence
open Actor PersonalOffer

structure Report where
  verdict : Verdict
  causes : List Reason
  known : List Reason
  defences : List Objection
  answer : PersonalOffer.Result
  account : Account
  direct : Option Bond
  deriving Repr, DecidableEq

def build (v : Reading) (f : File) (c : Option Choice) : Report :=
  ⟨assess v f.t, grounds v f.t, learned v f, objections f.t, reply v f.t c,
    residual f.t (c == some .accept), separate f⟩

def review (v : Reading) (f : File) : Option Report :=
  if fits f.t && available f.t f.cut f.answers then
    (single (given f.t f.cut f.answers)).map (build v f)
  else none

def Observed (f : File) (c : Option Choice) : Prop :=
  match c with
  | none => given f.t f.cut f.answers = []
  | some a => ∃ x, given f.t f.cut f.answers = [x] ∧ x.what.act = a

theorem seen_iff (f c) :
    single (given f.t f.cut f.answers) = some c ↔ Observed f c := by
  cases e : given f.t f.cut f.answers with
  | nil => cases c <;> simp [Observed,e,single]
  | cons x xs => cases xs <;> cases c <;> simp [Observed,e,single]

def paid (t : Tender) (c : Option Choice) :=
  if c = some .accept then t.frame.proposal.what.units else 0

theorem counted (t c) (h : Within t) :
    residual t (c == some Choice.accept) = settle t.frame.principal.units (paid t c) := by
  simp [paid, residual, taken, (remote_iff ..).mpr h.2.2.1, (same_iff ..).mpr h.2.2.2.1]




structure Description (v : Reading) (f : File) (c : Option Choice) (z : Report) : Prop where
  legal : Law v f.t z.verdict
  bases : z.causes = grounds v f.t
  awareness : z.known = learned v f
  barriers : z.defences = objections f.t
  fact : z.answer.seen = c
  grade : z.answer.authorized = c.bind (permission z.verdict (mayTake v f.t))
  left : z.answer.due = Verification.stillOwed f.t.frame.principal z.account
  sums : Balances f.t.frame.principal.units (paid f.t c) z.account
  title : ∀ b, z.direct = some b ↔ Title f b

theorem build_iff (v f c z) (h : Within f.t) :
    build v f c = z ↔ Description v f c z := by
  constructor
  · rintro rfl
    exact ⟨(assess_iff v f.t h _).mp (show assess v f.t = (build v f c).verdict from rfl),
      rfl,rfl,rfl,rfl,rfl,rfl,
      (settle_iff ..).mp (counted f.t c h).symm, separate_iff f⟩
  · intro d
    have a := (assess_iff v f.t h _).mpr d.legal
    have k := (counted f.t c h).trans ((settle_iff ..).mpr d.sums)
    have eq : separate f = z.direct := by
      cases e : separate f with
      | some b => exact ((d.title b).mpr ((separate_iff ..).mp e)).symm
      | none =>
        cases x : z.direct with
        | none => rfl
        | some b => exact e.symm.trans ((separate_iff ..).mpr ((d.title b).mp x))
    obtain ⟨_,g,n,r,b,q,w,_,_⟩ := d
    cases z with
    | mk law gs ns os ans ac side =>
      cases ans
      simp only at a k eq g n r b q w
      simp only [build, reply, result, a, k, eq, g, n, r, b, q, w]

def Supported (v : Reading) (f : File) (z : Report) :=
  Within f.t ∧ available f.t f.cut f.answers = true ∧
  ∃ c, Observed f c ∧ Description v f c z

theorem review_iff (v f z) : review v f = some z ↔ Supported v f z := by
  unfold review Supported
  split <;> rename_i h <;> simp only [Bool.and_eq_true, fits_iff] at h
  · simp only [Option.map_eq_some', seen_iff, build_iff v f _ z h.1, h.1, h.2, true_and]
  · exact iff_of_false (by simp) (fun w => h ⟨w.1,w.2.1⟩)

theorem legacy (v f) (h : Established v f.t) :
    (review v f).map Report.answer = judge v f.t f.cut f.answers := by
  have e := (fits_iff ..).mpr (oldWithin _ _ h)
  have s := (scope_iff ..).mpr h
  unfold review judge
  rw [e,s]
  cases available f.t f.cut f.answers <;> cases single (given f.t f.cut f.answers) <;>
    simp [build, oldReply v f.t h]

variable {v : Reading} {f : File} {z : Report}

theorem details (ok : review v f = some z) :
    Within f.t ∧ Observed f z.answer.seen ∧ Description v f z.answer.seen z := by
  obtain ⟨h,_,c,o,d⟩ := (review_iff ..).mp ok
  rw [d.fact]
  exact ⟨h,o,d⟩

theorem legal_iff (ok : review v f = some z) (a) :
    z.verdict = a ↔ Law v f.t a := by
  obtain ⟨h,_,d⟩ := details ok
  rw [← assess_iff v f.t h, (assess_iff v f.t h _).mpr d.legal]

theorem record_reasons (ok : review v f = some z) :
    (∀ a, a ∈ z.causes ↔ Cause v f.t a) ∧
    (∀ a, a ∈ z.known ↔ Informed v f a) ∧
    (∀ r, r ∈ z.defences ↔ Justifies f.t r) ∧
    (z.verdict = .mayRefuse ↔ ∃ r, r ∈ z.defences) := by
  have d := (details ok).2.2
  rw [d.bases, d.awareness, d.barriers]
  exact ⟨grounds_iff v f.t,learned_iff v f,objection_iff f.t,
    (legal_iff ok .mayRefuse).trans (excuse_iff f.t)⟩

theorem answer_eq (ok : review v f = some z) :
    z.answer = reply v f.t z.answer.seen := by
  obtain ⟨h,_,d⟩ := details ok
  exact congrArg Report.answer ((build_iff v f _ _ h).mpr d).symm

theorem balance (ok : review v f = some z) :
    z.account.credited = paid f.t z.answer.seen ∧
    z.account.openAmount + z.account.credited = f.t.frame.principal.units ∧
    z.account.extra = 0 ∧
    (z.account.openAmount = 0 ↔ z.answer.seen = some .accept ∧
      f.t.frame.proposal.what.units = f.t.frame.principal.units) := by
  obtain ⟨h,_,d⟩ := details ok
  have p : 0 < f.t.frame.proposal.what.units := h.2.2.2.1.1.2.2.2
  have le := h.2.2.2.1.2
  obtain ⟨a,b,c⟩ := d.sums
  by_cases e : z.answer.seen = some .accept <;> simp [paid, e] at b ⊢ <;> omega



theorem actual (ok : review v f = some z) (place : Nat) :
    Instalments.actual (parts f.t)
      ⟨f.t.frame.asDebtor,place,z.answer.seen == some .accept⟩ f.cut = z.account := by
  obtain ⟨h,_,d⟩ := details ok
  have e := ((review_iff ..).mp ok).2.1
  simp only [available, Bool.and_eq_true, and_assoc] at e
  have q := h.2.2.2.1.1
  have a := (Instalments.admissible_iff (parts f.t) f.t.frame.asDebtor).mpr
    (h.2.2.2.2.imp_left fun eq => ⟨q,eq⟩)
  have time : f.t.frame.asDebtor.time.through f.cut = true := e.1
  rw [← (settle_iff ..).mpr d.sums]
  simp only [Instalments.actual,a]
  by_cases s : z.answer.seen = some .accept <;>
    simp [Dogma.balance,volume,paid,s,time,(direct_iff ..).mpr q,parts] <;> rfl

theorem original_iff (ok : review v f = some z) (d : Demand) :
    z.answer.due = some d ↔ 0 < z.account.openAmount ∧
    d = ⟨f.t.frame.principal.creditor,f.t.frame.principal.debtor,
      f.t.frame.principal.conduct,f.t.frame.principal.object,z.account.openAmount⟩ := by
  rw [(details ok).2.2.left, Verification.remains]

theorem untouched (ok : review v f = some z) (h : z.answer.seen ≠ some .accept) :
    z.answer.due = some f.t.frame.principal.answer ∧
    z.account.openAmount = f.t.frame.principal.units := by
  obtain ⟨a,b,_,c⟩ := balance ok
  have q : 0 < z.account.openAmount := Nat.pos_of_ne_zero fun e => h (c.mp e).1
  simp [a, paid, h] at b
  exact ⟨(original_iff ok _).mpr ⟨q, by rw [b]; rfl⟩,b⟩



theorem reduced_iff (ok : review v f = some z) :
    z.account.openAmount < f.t.frame.principal.units ↔ z.answer.seen = some .accept := by
  have pos : 0 < f.t.frame.proposal.what.units := (details ok).1.2.2.2.1.1.2.2.2
  obtain ⟨a,b,_⟩ := balance ok
  by_cases e : z.answer.seen = some .accept <;> simp [a, paid, e] at b ⊢ <;> omega

def Report.demands (z : Report) :=
  z.answer.due.toList ++ z.direct.toList.map Bond.answer

theorem demands_iff (ok : review v f = some z) (d : Demand) :
    d ∈ z.demands ↔
      (0 < z.account.openAmount ∧ d = ({f.t.frame.principal with
        units := z.account.openAmount} : Bond).answer) ∨
      ∃ b, Title f b ∧ b.answer = d := by
  have mem {α : Type} (o : Option α) (x : α) : x ∈ o.toList ↔ o = some x := by
    cases o <;> simp [Option.toList, eq_comm (a:=x)]
  simp only [Report.demands, Joint.append, List.mem_map, mem, (details ok).2.2.title,
    original_iff ok]
  rfl



theorem against_iff (ok : review v f = some z) (d : Demand) :
    (d ∈ z.demands ∧ d.against = f.t.frame.proposal.what.giver) ↔
      ∃ p, f.contract = some p ∧ Independent f p ∧ (promise p).answer = d := by
  rw [demands_iff ok]
  constructor
  · rintro ⟨(⟨_,rfl⟩|⟨b,⟨p,e,h,rfl⟩,a⟩),who⟩
    · exact False.elim ((details ok).1.2.2.1.1 who.symm)
    · exact ⟨p,e,h,a⟩
  · rintro ⟨p,e,h,rfl⟩
    exact ⟨.inr ⟨promise p,⟨p,e,h,rfl⟩,rfl⟩, h.2.2.2.2.1⟩

theorem noTitle (ok : review v f = some z) :
    (¬ ∃ d ∈ z.demands, d.against = f.t.frame.proposal.what.giver) ↔
    ¬ ∃ p, f.contract = some p ∧ Independent f p := by
  simp only [against_iff ok]
  constructor
  · rintro n ⟨p,e,h⟩
    exact n ⟨_,p,e,h,rfl⟩
  · rintro n ⟨_,p,e,h,_⟩
    exact n ⟨p,e,h⟩

theorem informedAlone (ok : review v f = some z) (a : Reason) (seen : a ∈ z.known)
    (alone : f.contract = none) :
    Informed v f a ∧ z.direct = none ∧
    ∀ d ∈ z.demands, d.byWhom = f.t.frame.principal.creditor ∧
      d.against = f.t.frame.principal.debtor ∧ d.against ≠ f.t.frame.proposal.what.giver := by
  have no (b) : ¬ Title f b := by simp [Title,alone]
  refine ⟨((record_reasons ok).2.1 a).mp seen,?_,?_⟩
  · cases e : z.direct with
    | none => rfl
    | some b => exact False.elim (no b (((details ok).2.2.title b).mp e))
  · intro d m
    rcases (demands_iff ok d).mp m with ⟨_,rfl⟩|⟨b,h,_⟩
    · exact ⟨rfl,rfl,Ne.symm (details ok).1.2.2.1.1⟩
    · exact False.elim (no b h)



theorem changeKnowledge (v f ns) :
    review v {f with news := ns} =
    (review v f).map (fun z => {z with known := learned v {f with news := ns}}) := by
  simp only [review]
  split <;> cases single (given f.t f.cut f.answers) <;> rfl

theorem changeContract (v f p) :
    review v {f with contract := p} =
    (review v f).map (fun z => {z with direct := separate {f with contract := p}}) := by
  simp only [review]
  split <;> cases single (given f.t f.cut f.answers) <;> rfl



def Predictable (v : Reading) (a : Reason) : Prop :=
  ∃ inferClaim : Tender → Moment → List (Item Response) → List Notice → Bool,
    ∀ f z, review v f = some z → a ∈ z.known →
      (inferClaim f.t f.cut f.answers f.news = true ↔
        ∃ d ∈ z.demands, d.against = f.t.frame.proposal.what.giver)

theorem noPredictor (ok : review v f = some z) {a : Reason} (seen : a ∈ z.known)
    (alone : f.contract = none) (p : Item Pact) (h : Independent f p) :
    ¬ Predictable v a := by
  rintro ⟨inferClaim,rule⟩
  let g := {f with contract := some p}
  let w := {z with direct := separate g}
  have nextCase : review v g = some w := by
    rw [changeContract,ok]
    rfl
  have absent := (noTitle ok).mpr (by simp [alone])
  have present : ∃ d ∈ w.demands, d.against = g.t.frame.proposal.what.giver :=
    ⟨_, (against_iff nextCase _).mpr ⟨p,rfl,h,rfl⟩⟩
  exact absent ((rule f z ok seen).mp ((rule g w nextCase seen).mpr present))

end Dogma.Foreign.PartialDefence

namespace Dogma.Foreign.PartialDefence.Cash
open PersonalOffer Revision




def tape (t : Tender) (start : Moment) (c : Option Choice) : List Life.Event :=
  let b := t.frame.principal
  let first : Life.Event := ⟨b.source,b.key,start.day,start.pos,.opened⟩
  if c = some .accept then [first, Foundations.toLedger (FullThird.asCash t.frame)]
  else [first]




def monetary (e : Life.Event) : Bool :=
  match e.fact with
  | .security .. => false
  | _ => true

theorem unchanged (terms es) :
    Compare.B.sums terms es = Compare.B.sums terms (es.filter monetary) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter_cons, Compare.B.sums]
    cases k : monetary e with
    | true => simp only [if_true, Compare.B.sums, ih]
    | false =>
      have idle : Compare.B.effect terms e = .idle := by
        cases e with
        | mk _ _ _ _ fact => cases fact <;> first | rfl | contradiction
      simp [idle, ih]

def aligned (f : File) (start : Moment) (z : Report) (q : Integrated.Request) :=
  let h := (principalInput q.input.story).raw
  let r := f.t.frame
  FullThird.linked r h.terms && r.principal.deal == h.terms.debt &&
  r.principal.source != r.proposal.uid && start.earlier r.proposal.time &&
  f.cut.day == h.asOf && (Life.visible h).filter monetary == tape f.t start z.answer.seen

def SameCash (f : File) (start : Moment) (z : Report) (q : Integrated.Request) :=
  let h := (principalInput q.input.story).raw
  let r := f.t.frame
  FullThird.Linked r h.terms ∧ r.principal.deal = h.terms.debt ∧
  r.principal.source ≠ r.proposal.uid ∧ start.earlier r.proposal.time = true ∧
  f.cut.day = h.asOf ∧ (Life.visible h).filter monetary = tape f.t start z.answer.seen

theorem aligned_iff (f start z q) :
    aligned f start z q = true ↔ SameCash f start z q := by
  simp [aligned, SameCash, FullThird.linked_iff, and_assoc]

def compare (v : Reading) (f : File) (start : Moment) (q : Integrated.Request)
    (p : Integrated.Policy) :=
  (Integrated.evaluate q p,
    (review v f).bind fun z => if aligned f start z q then some z.account else none)

theorem compare_iff (v f s q p a) :
    (compare v f s q p).2 = some a ↔
      ∃ z, Supported v f z ∧ SameCash f s z q ∧ z.account = a := by
  simp only [← review_iff, ← aligned_iff]
  cases e : review v f with
  | none => simp [compare,e]
  | some z => cases h : aligned f s z q <;> simp [compare,e,h]



theorem projected {v f s q p a}
    (ok : (compare v f s q p).2 = some a) :
    Amount.Bridge.predict q.input = (a.credited, 0, a.openAmount, a.credited, a.extra) := by
  obtain ⟨z,sc,⟨link,_,_,_,_,events⟩,rfl⟩ := (compare_iff ..).mp ok
  have units := link.2.2.2.2.2.2
  have h := (review_iff ..).mpr sc
  have current := (details h).2.2.sums
  have le : paid f.t z.answer.seen ≤ f.t.frame.principal.units := by
    unfold paid
    split
    · exact (details h).1.2.2.2.1.2
    · exact Nat.zero_le _
  have payee : f.t.frame.proposal.what.recipient = (principalInput q.input.story).raw.terms.creditor :=
    link.2.1.1.2.2.1.2.1.symm.trans link.2.2.2.2.2.1
  have sum : Compare.B.sums (principalInput q.input.story).raw.terms (tape f.t s z.answer.seen) =
      (paid f.t z.answer.seen, 0) := by
    by_cases e : z.answer.seen = some .accept <;>
      simp [tape, e, paid, Compare.B.sums, Foundations.toLedger, FullThird.asCash, Compare.B.effect, payee]
  unfold Amount.Bridge.predict
  dsimp only
  rw [unchanged, events, sum, ← units, ← (settle_iff ..).mpr current]
  simp [settle, Nat.min_eq_right le]

theorem total {v f s q p a r}
    (ok : (compare v f s q p).2 = some a)
    (prev : (compare v f s q p).1 = .ok r) :
    (r.answer.principal.book.credited, r.answer.principal.book.remaining,
     r.answer.principal.book.excess) = (a.credited, a.openAmount, a.extra) := by
  have same := (Amount.Bridge.aggregate q p r prev).trans (projected ok)
  simp only [Amount.Bridge.totals, Prod.mk.injEq] at same
  exact Prod.ext same.2.2.2.1 (Prod.ext same.2.2.1 same.2.2.2.2)

end Dogma.Foreign.PartialDefence.Cash
