import Dogma.InKindNextLaw




set_option autoImplicit false

namespace Dogma.Assumption.Takeover.InKindNext
open Secondary Secondary.Means.Instant Offset


def line (f : File) (c : Choice) : Option Result :=
  match question f with
  | some (.ordinary (some (.assessed _))) => Add.here f.view f.rest f.cut c
  | _ => none

theorem line_iff (f c r) :
    line f c = some r ↔ Reviewable f ∧ Known f.rest c ∧
      ∃ n s, HearingAt f.rest f.cut n ∧ Posted f c s ∧ report f.view f.rest f.cut n c s = r := by
  by_cases ok : Reviewable f
  · obtain ⟨e,q⟩ := (reviewable_iff ..).mpr ok
    obtain ⟨rows,u,_⟩ := (ask_iff ..).mp ((assessed_iff ..).mp q).2
    rw [line,q]
    change Add.here _ _ _ _ = some r ↔ _
    rw [Presentation.Tried.record]
    constructor
    · rintro ⟨rs,g,m⟩
      obtain ⟨k,_,n,s,h,a,p⟩ := (found_iff _ _ _ _ g _ _).mp m
      exact ⟨ok,k,n,s,h,(posted_iff ..).mp a,p⟩
    rintro ⟨_,k,n,s,h,a,p⟩
    exact ⟨_,u,(found_iff _ _ _ _ u ..).mpr
      ⟨k,owns ok.1.1 k,n,s,h,(posted_iff ..).mpr a,p⟩⟩
  simp only [ok,false_and,iff_false]
  unfold line
  split
  · rename_i e q
    exact False.elim (ok ((reviewable_iff ..).mp ⟨e,q⟩))
  intro h
  cases h

theorem amounts_iff (f c z) :
    (∃ r, line f c = some r ∧ r.maySeek.allows z = true) ↔
      Reviewable f ∧ Permitted f.view f.rest f.cut c z := by
  by_cases ok : Reviewable f
  · obtain ⟨e,q⟩ := (reviewable_iff ..).mpr ok
    obtain ⟨rows,u,_⟩ := (ask_iff ..).mp ((assessed_iff ..).mp q).2
    rw [and_iff_right ok,←correspondence _ _ _ _ u]
    apply exists_congr
    intro r
    apply and_congr_left
    intro _
    rw [line,q]
    change Add.here _ _ _ _ = some r ↔ _
    rw [Presentation.Tried.record]
    exact ⟨fun ⟨rs,g,m⟩ => (Option.some.inj (g.symm.trans u)) ▸ m,fun m => ⟨_,u,m⟩⟩
  simp [line_iff,ok]

theorem conservation {f c r} (h : line f c = some r) :
    Received f.book.relation.debt f.first.time
      (Presentation.Prefix.cash (Presentation.Prefix.prior f.book)) f.opening.credited ∧
    f.opening.credited + r.booked.cash + r.booked.net + r.booked.principalLeft =
      f.agreement.text.subject.units ∧
    r.canOffset ≤ r.booked.principalLeft ∧ r.canOffset ≤ r.booked.oppositeLeft ∧
    r.canDebit = 0 ∧
    ∀ z, r.maySeek.allows z = true →
      z ≤ r.booked.principalLeft ∧ z ≤ r.refusedOrLate ∧ z ≤ f.book.relation.bound := by
  obtain ⟨ok,k,n,s,hearing,post,rfl⟩ := (line_iff ..).mp h
  have general := ok.1.1
  have u := (consult_iff f.view f.rest f.cut _).mpr ⟨n,hearing,rfl⟩
  have m := (found_iff _ _ _ _ u c _).mpr
    ⟨k,owns general k,n,s,hearing,(posted_iff ..).mpr post,rfl⟩
  obtain ⟨total,p,q,_,limits⟩ := intact _ _ _ _ u _ _ m
  have start := (Presentation.Prefix.opening_iff f.book f.opening).mp rfl
  obtain ⟨num,received,face,amount,extra⟩ := start
  have pos := ok.1.2.1
  have zero : f.opening.extra = 0 := extra.resolve_left (Nat.ne_of_gt pos)
  have paid : f.opening.credited = num := by simpa [zero] using amount
  have units : f.book.relation.debt.units = f.agreement.text.subject.units := by
    rw [general.1.2.1]
    rfl
  change _ = f.opening.openAmount at total
  refine ⟨paid.symm ▸ received,?_,p,q,noDebit general c _ _,limits⟩
  omega



theorem offset_iff {f c r} (h : line f c = some r) (one : f.view.repeatRule = .once)
    (n : Nat) (pos : 0 < n) :
    ∃ s, Posted f c s ∧
      (n ≤ r.canOffset ↔
        (∃ size b, Hearing.applyLimit f.view.law.hearing
          (trial f.view.law f.rest.facts f.cut size c.path) f.cut
          (initial f.rest.facts s) = some b ∧ b.net = n) ∧
        (Quota.applies f.view.quota f.rest.facts c.path = true →
          n + s.offset f.rest.facts.principal.b.key ≤ f.rest.facts.ban.scope.above)) := by
  obtain ⟨_,_,_,s,_,p,rfl⟩ := (line_iff ..).mp h
  refine ⟨s,p,?_⟩
  simp only [report,one]
  exact Quota.attainable _ _ _ _ _ _ n pos



theorem reciprocal {f c r} (h : line f c = some r) (pos : 0 < r.canOffset) :
    let a := f.rest.facts.principal
    let b := f.rest.facts.opposite
    c.path.counter = true ∧ a.b.debtor = b.b.creditor ∧ a.b.creditor = b.b.debtor ∧
    b.b.object = .thing f.second.what.kind ∧ a.fungible = true ∧ b.fungible = true := by
  obtain ⟨ok,_,_,s,_,_,rfl⟩ := (line_iff ..).mp h
  have cap := (Quota.left_iff f.view.quota f.rest.facts s c.path _ 1).mp pos
  have active : openAt f.view.law f.rest.facts f.cut c.path = true := by
    cases neg : openAt f.view.law f.rest.facts f.cut c.path with
    | true => rfl
    | false => cases v : f.view.repeatRule <;> simp [maxNet,v,ceiling,neg] at cap
  simp only [openAt,Bool.and_eq_true] at active
  have t := active.1.1
  obtain ⟨right,_,_,_,⟨a,b⟩,same,kind,_⟩ := (Hearing.threshold_iff ..).mp t
  have eq : f.rest.facts.principal.b.object = f.rest.facts.opposite.b.object := same
  have obj := objectKind ok.1.1
  rcases kind with ⟨z,money⟩ | ⟨_,u,w⟩
  · change f.rest.facts.principal.b.object = .money z at money
    simp [obj] at money
  have other : f.rest.facts.principal.b.creditor = f.rest.facts.opposite.b.debtor := by
    simpa [probe] using b
  simp only [Bool.and_eq_true] at right
  exact ⟨right.2,a,other,eq.symm.trans obj,u,w⟩



def Enough (v : Means.Reading) (n x cover : Nat) :=
  n ≤ x ∧ ((v = .uncovered ∧ n + cover ≤ x) ∨
    (v = .exhaust ∧ cover = 0) ∨ (v = .complete ∧ cover < x))

theorem maximum_iff (v : Means.Reading) (o m used cover bound n : Nat)
    (hm : m ≤ o) (hu : used ≤ o) (pos : 0 < n) :
    (∃ z, (amounts v o m used cover 0 bound).allows z = true ∧ n ≤ z) ↔
      n ≤ bound ∧ ∃ x, x ≤ m ∧ x ≤ o - used ∧ Enough v n x cover := by
  constructor
  · rintro ⟨z,allowed,le⟩
    obtain ⟨x,k,course,valid,rfl⟩ :=
      (Means.Instant.amounts_iff _ _ _ _ _ _ _ _ hm hu).mp allowed
    have zero : k = 0 := by simp [Means.admissible] at valid; exact valid.2
    obtain ⟨limit,free⟩ := Nat.le_min.mp le
    rw [zero] at free
    simp only [Means.union,Nat.add_zero,Nat.sub_zero] at free
    have facts := Means.same _ _ _ _ _ _ course
    exact ⟨limit,x,by omega,by omega,(Means.size _ _ _ _ pos).mp free⟩
  rintro ⟨limit,x,xm,xo,ok⟩
  have hi := (Means.live o m used 0 hm (by omega)).2
  simp only [Nat.sub_zero] at hi
  have free : n ≤ Means.access v (min m (o-used)) cover := by
    apply (Means.size _ _ _ _ pos).mpr
    refine ⟨by have := ok.1; omega,?_⟩
    rcases ok.2 with ⟨a,l⟩ | b | ⟨a,l⟩
    · exact Or.inl ⟨a,by omega⟩
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ⟨a,by omega⟩)
  refine ⟨_,(Means.Instant.amounts_iff _ _ _ _ _ _ _ _ hm hu).mpr
    ⟨_,0,hi,by simp [Means.admissible],rfl⟩,Nat.le_min.mpr ⟨limit,?_⟩⟩
  simpa [Means.union] using free

def Grounded (f : File) (left cover : Nat) :=
  f.n ≤ f.book.relation.bound ∧ ∃ x,
    (x ≤ f.first.what.amount ∧ Trigger f x) ∧ x ≤ left ∧ Enough f.view.treatment f.n x cover

theorem reach_iff {f c r} (h : line f c = some r) :
    (∃ z, r.maySeek.allows z = true ∧ f.n ≤ z) ↔ Grounded f r.booked.principalLeft r.canOffset := by
  obtain ⟨ok,_,n,s,hearing,posted,rfl⟩ := (line_iff ..).mp h
  have pos := positive ok.1.1
  obtain ⟨hm,hu,_⟩ := numeric f.view f.rest f.cut c n s hearing ((posted_iff ..).mpr posted)
  simp only [report,noDebit ok.1.1,maximum_iff _ _ _ _ _ _ _ hm hu pos,Grounded,observed]
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  constructor
  · rintro ⟨le,rest,yes⟩
    exact ⟨(trigger_iff hearing x (Nat.lt_of_lt_of_le pos yes.1)).mp le,rest,yes⟩
  rintro ⟨le,rest,yes⟩
  exact ⟨(trigger_iff hearing x (Nat.lt_of_lt_of_le pos yes.1)).mpr le,rest,yes⟩



theorem possible_iff (f : File) :
    (∃ e, question f = some (.ordinary (some (.assessed e))) ∧ e.allows true = true) ↔
    Reviewable f ∧ ∃ c s, Known f.rest c ∧ Posted f c s ∧
      Grounded f (Register.room s f.rest.facts.principal)
        (Quota.availableNow f.view.quota f.view.repeatRule f.view.law f.rest.facts f.cut s c.path) := by
  constructor
  · rintro ⟨e,q,yes⟩
    obtain ⟨ok,proof⟩ := (reading_iff ..).mp q
    obtain ⟨c,z,permit,amount⟩ := (proof true).mp yes
    obtain ⟨r,row,cap⟩ := (amounts_iff f c z).mpr ⟨ok,permit⟩
    have basis := (reach_iff row).mp ⟨z,cap,of_decide_eq_true amount⟩
    obtain ⟨_,known,_,s,_,post,rfl⟩ := (line_iff ..).mp row
    exact ⟨ok,c,s,known,post,basis⟩
  rintro ⟨ok,c,s,known,post,basis⟩
  obtain ⟨e,q⟩ := (reviewable_iff ..).mpr ok
  obtain ⟨n,hearing⟩ := ok.2.1
  have row := (line_iff f c _).mpr ⟨ok,known,n,s,hearing,post,rfl⟩
  obtain ⟨z,cap,amount⟩ := (reach_iff row).mpr basis
  have permit := ((amounts_iff f c z).mp ⟨_,row,cap⟩).2
  exact ⟨e,q,(((reading_iff ..).mp q).2 true).mpr ⟨c,z,permit,decide_eq_true amount⟩⟩


theorem paper_not_paid (p s e copy who act k n) :
    Register.decideAct p s e copy who act ≠ some (.paid k n) := by
  unfold Register.decideAct
  dsimp only
  repeat' split <;> try simp

theorem deliveries (q p a w s es z t) (run : Quota.Follows q p a w s es z)
    (visible : ∀ i ∈ es, i.time.through t = true) :
    let b := a.facts.principal.b
    z.money b.key = s.money b.key + volume b t (Presentation.Prefix.cash es) := by
  let b := a.facts.principal.b
  change z.money b.key = s.money b.key + volume b t (Presentation.Prefix.cash es)
  induction run with
  | nil => simp [Presentation.Prefix.cash,volume]
  | @cons s e es changeOut z step _ ih =>
    have atDate := visible e (List.mem_cons.mpr (.inl rfl))
    rw [ih (fun i l => visible i (List.mem_cons.mpr (.inr l)))]
    obtain ⟨delta,raw,_,trimmed,_⟩ := (Quota.post_iff ..).mp step
    rw [←trimmed]
    cases k : e.what with
    | delivery key who =>
      simp only [Register.inspect,k] at raw
      obtain ⟨copy,act,_,_,_,_,out⟩ := (Register.delivered_iff ..).mp raw
      have same : (Register.apply s (Quota.trim q a.facts s w delta)).money b.key =
          s.money b.key := by
        cases delta with
        | paid j n => exact False.elim (paper_not_paid _ _ _ _ _ _ j n out)
        | net i x y n => simp only [Quota.trim]; repeat' first | rfl | split
        | _ => rfl
      rw [same]
      simp [Presentation.Prefix.cash,List.filterMap,k]
    | payment msg =>
      simp only [Register.inspect,k] at raw
      obtain ⟨claim,_,lookup,_,_,_,proper,_,eq⟩ := (Register.cash_iff ..).mp raw
      rw [eq]
      let d : Item Delivery := ⟨e.uid,e.deal,e.time,msg⟩
      have id : b.direct d = true ↔ b.key = msg.forKey := by
        rw [direct_iff]
        constructor
        · exact fun good => good.2.1.symm
        intro same
        have found : (Quota.book q p a w).rights b.key = some a.facts.principal := by
          simp [Quota.book,registry,b]
        rw [same] at found
        cases Option.some.inj (lookup.symm.trans found)
        exact proper
      have date : d.time.through t = true := atDate
      have head : Presentation.Prefix.cash (e :: es) = d :: Presentation.Prefix.cash es := by
        simp [Presentation.Prefix.cash,List.filterMap,k,d]
      rw [head,volume]
      simp only [date,true_and,id,Quota.trim,Register.apply,Nat.add_assoc]

theorem actual_iff {f c r} (h : line f c = some r) (n : Nat) :
    r.booked.cash = n ↔
      Received f.rest.facts.principal.b f.cut
        (Presentation.Prefix.cash (Register.through f.rest.entries f.cut)) n := by
  obtain ⟨_,_,_,s,_,⟨_,path⟩,rfl⟩ := (line_iff ..).mp h
  have total := deliveries _ _ _ _ _ _ _ f.cut path (fun _ i => (List.mem_filter.mp i).2)
  rw [←received_iff]
  change s.money f.rest.facts.principal.b.key = n ↔ _
  simp only [total,Nat.zero_add]

end Dogma.Assumption.Takeover.InKindNext
