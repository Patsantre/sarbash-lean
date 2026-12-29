import Dogma.FutureDescription




set_option autoImplicit false
namespace Dogma.Cession.Prospect.FutureDescription
open Individual Named.General.Sums

theorem given_iff (i r w t q) (a : Applies i) (s : Signed i w)
    (d : deadline i r = some t) :
    assess i r = .ok q ↔ Prepared i r t w q ∧ Data i q.clause ∧ UniqueTarget i q := by
  simp only [assess,(duty_iff _).mpr a,nextStep,(signed_iff ..).mpr s,inspectText,d]
  change nextStep (prepare i r t w) (verify i) = .ok q ↔ _
  rw [next_ok]
  simp [prepare_iff,verify_iff,and_assoc]
  constructor
  · rintro ⟨_,p,rfl,f,u⟩
    exact ⟨p,f,u⟩
  rintro ⟨p,f,u⟩
  exact ⟨q,p,rfl,f,u⟩

def byNumber (i : Input) (r : Limit) (t : Moment) (d : Deal) (n : Key) :=
  form i r t .described {seller:=i.terms.seller,deal:=some d,key:=some n} .nominal .live

theorem exactPair (i r t d n) (h : UniqueTarget i (byNumber i r t d n)) :
    pair i.target = (d,n) := by
  obtain ⟨_,_,_,_,_,within⟩ := h.2.2.1
  obtain ⟨_,_,_,_,_,deal,_,_,_,_,key,_⟩ := within
  apply Prod.ext
  · simpa [byNumber,form,showAs,eq_comm,pair] using deal
  · simpa [byNumber,form,showAs,eq_comm,pair,ref] using key



theorem register_iff (i r d k t q) (a : Applies i) (s : Signed i (.register d k))
    (dt : deadline i r = some t) :
    assess i r = .ok q ↔ ∃ e, FromCell i d k e ∧ e.fixed.through t = true ∧
      q = byNumber i r t d e.number ∧ pair i.target = (d,e.number) ∧
      Data i q.clause ∧ UniqueTarget i q := by
  rw [given_iff i r _ t q a s dt]
  constructor
  · rintro ⟨⟨e,src,early,rfl⟩,f,u⟩
    exact ⟨e,src,early,rfl,exactPair i r t d e.number u,f,u⟩
  rintro ⟨e,src,early,v,_,f,u⟩
  exact ⟨⟨e,src,early,v⟩,f,u⟩

theorem noLateFromChoice (i q) :
    verify i q ≠ .stop (.fails .late) := by
  simp only [verify]
  intro h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  unfold reason at h
  split at h <;> try contradiction
  split at h <;> contradiction

theorem late_iff (i r d k t e) (a : Applies i) (s : Signed i (.register d k))
    (dt : deadline i r = some t) (src : FromCell i d k e) :
    assess i r = .stop (.fails .late) ↔ t.earlier e.fixed = true := by
  obtain ⟨u,v,c,g,o,p⟩ := src
  simp only [assess,(duty_iff _).mpr a,nextStep,(signed_iff ..).mpr s,inspectText,dt]
  simp [prepare,u,v,c,g,o,p]
  cases h : e.fixed.through t <;> simp [nextStep,noLateFromChoice]
  all_goals simp only [← Bool.not_eq_true,Moment.through_iff,Moment.before_iff] at h ⊢
  all_goals omega



theorem difference_iff (i d k t e) (a : Applies i) (s : Signed i (.register d k))
    (dt : deadline i .transfer = some t) (src : FromCell i d k e) :
    let q := byNumber i .transfer t d e.number
    (assess i .birth = .stop (.fails .late) ∧ assess i .transfer = .ok q) ↔
      i.target.born.earlier e.fixed = true ∧ e.fixed.through t = true ∧
      Data i q.clause ∧ UniqueTarget i q := by
  dsimp only
  rw [late_iff i .birth d k i.target.born e a s rfl src,
      given_iff i .transfer _ t _ a s dt]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨e',src',u,_⟩,f,k'⟩
    have eq := Option.some.inj (src'.1.symm.trans src.1)
    subst e'
    exact ⟨u,f,k'⟩
  rintro ⟨u,f,k'⟩
  exact ⟨⟨e,src,u,rfl⟩,f,k'⟩



def Common (i : Input) (r : Limit) (q : Test) :=
  Basis i r q ∧ Data i q.clause

theorem previousCheck (i r q) (h : Common i r q) :
    assess i r = .ok q ↔ check .strict q.method q.clause i.book i.target q.clause.date = true := by
  rw [assess_iff,check_iff]
  simp only [Complies,Identified,UniqueTarget,h.1,h.2,h.2.2.2.2,true_and]

structure Request where
  cut : Moment
  permitted : Bool
  units : Nat
  deriving Repr



def title (i : Input) (r : Limit) (p : Request) : Option Outcome :=
  match assess i r with
  | .stop _ => none
  | .ok q => assign .strict q.method q.clause i.book i.target p.cut i.seen p.permitted p.units

def Transfer (i : Input) (r : Limit) (p : Request) (u : Outcome) :=
  ∃ q, Complies i r q ∧
    whenAt q.clause.terms i.target i.target.born = some u.acquired.date ∧
    Frame .strict q.clause i.book i.target u.acquired.date ∧
    Passage q.clause i.book i.target u.acquired.date p.cut i.seen p.permitted p.units u

theorem title_iff (i r p u) : title i r p = some u ↔ Transfer i r p u := by
  constructor
  · unfold title
    split
    · simp
    rename_i q h
    intro k
    obtain ⟨date,ok,pass⟩ := (assign_iff ..).mp k
    exact ⟨q,(assess_iff ..).mp h,date,ok.1,pass⟩
  rintro ⟨q,c,date,f,pass⟩
  rw [title,(assess_iff ..).mpr c]
  exact (assign_iff ..).mpr ⟨date,⟨f,c.2.2⟩,pass⟩



theorem previousAnswer (i r q p) (h : Common i r q) :
    title i r p =
      assign .strict q.method q.clause i.book i.target p.cut i.seen p.permitted p.units := by
  rw [title,basis_run i r q h.1]
  cases v : verify i q with
  | ok z =>
    have eq := ((verify_iff ..).mp v).1
    rw [eq]
  | stop e =>
    cases k : assign .strict q.method q.clause i.book i.target p.cut i.seen p.permitted p.units with
    | none => rfl
    | some u =>
      have target := ((assign_iff ..).mp k).2.1.2
      have y := (verify_iff i q q).mpr ⟨rfl,h.2,target⟩
      rw [v] at y
      contradiction

theorem previousChoice (i r q p u) (h : Common i r q) :
    title i r p = some u ↔
      choose .strict q.method q.clause i.book p.cut i.seen p.permitted p.units = some (i.target,u) := by
  rw [previousAnswer i r q p h,choose_iff]



theorem wholeChoice_iff (i r q p) (h : Common i r q) :
    let old := choose .strict q.method q.clause i.book p.cut i.seen p.permitted p.units
    (title i r p).map (fun u => (i.target,u)) = old ↔
      ∀ x u, old = some (x,u) → x = i.target := by
  intro old
  have eq (u) : title i r p = some u ↔ old = some (i.target,u) := previousChoice i r q p u h
  constructor
  · intro same x u k
    rw [← same] at k
    cases v : title i r p <;> simp [v] at k
    exact k.1.symm
  intro only
  cases v : old with
  | none =>
    cases w : title i r p with
    | none => rfl
    | some u => rw [v] at eq; exact (Option.noConfusion ((eq u).mp w))
  | some z =>
    obtain ⟨x,u⟩ := z
    have k := only x u v
    subst x
    rw [(eq u).mpr v]
    rfl


theorem sameAgreement (i r q) (h : Basis i r q) : q.clause.terms = i.terms := by
  obtain ⟨_,w,_,t,_,p⟩ := h
  cases w with
  | words | onlyLive => rw [show q = _ from p]; rfl
  | register _ _ => obtain ⟨_,_,_,rfl⟩ := p; rfl



theorem holders (i r p u) (h : title i r p = some u) :
    let x := i.target
    let t := u.acquired.date
    let paid := volume x.right.b t i.book.cash
    let due := x.right.b.units - paid
    u.atStart = ⟨i.terms.seller,x.born⟩ ∧ u.acquired.party = i.terms.buyer ∧
    x.born.through t = true ∧ whenAt i.terms x x.born = some t ∧
    u.part.acquired = {x.right with b:={x.right.b with creditor:=i.terms.buyer,units:=min due p.units}} ∧
    u.part.prior = {x.right with b:={x.right.b with units:=due-min due p.units}} ∧
    paid + u.part.prior.b.units + u.part.acquired.b.units = x.right.b.units := by
  obtain ⟨q,c,date,_,_⟩ := (title_iff ..).mp h
  have k := sameAgreement i r q c.1
  rw [previousAnswer i r q p ⟨c.1,c.2.1⟩] at h
  obtain ⟨a,b,g,_,_,full,left,_,_,sum⟩ := allocation _ _ _ _ _ _ _ _ _ _ h
  rw [k] at a b date full
  exact ⟨a,b,g,date,full,left,sum⟩


theorem noPermission (i r p) (h : p.permitted = false) : title i r p = none := by
  cases ans : title i r p with
  | none => rfl
  | some u =>
    obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,yes,_⟩,_⟩ := (title_iff ..).mp ans
    rw [h] at yes
    contradiction




def status (s : Result Test) : Result Unit := nextStep s fun _ => .ok ()

def compareLimits (i : Input) := (status (assess i .birth),status (assess i .transfer))

theorem status_iff (i r) :
    status (assess i r) = .ok () ↔ ∃ q, Complies i r q := by
  simp [status,next_ok,assess_iff]

theorem question_iff (i r g) :
    status (assess i r) = .stop (.ask g) ↔ Blocked i r (.ask g) := by
  simp [status,next_stop,assess_stop_iff]

theorem failure_iff (i r d) :
    status (assess i r) = .stop (.fails d) ↔ Blocked i r (.fails d) := by
  simp [status,next_stop,assess_stop_iff]

private theorem sameForm (i : Input) (m d b c)
    (before : i.terms.agreed.earlier i.target.born = true) :
    status (verify i (form i .birth i.target.born m d b c)) =
    status (verify i (form i .transfer i.target.born m d b c)) := by
  have ok : reliable i (form i .birth i.target.born m d b c).clause =
      reliable i (form i .transfer i.target.born m d b c).clause := by
    simp [reliable,form,timing,compatible,compared,before]
    <;> rfl
  have distribute (p : Prop) [Decidable p] (u v : Result Test) :
      status (if p then u else v) = (if p then status u else status v) := by split <;> rfl
  simp only [verify,ok,distribute]
  rfl

theorem sameDay (i : Input) (dt : deadline i .transfer = some i.target.born) :
    status (assess i .birth) = status (assess i .transfer) := by
  cases a : duty i with
  | stop e => simp [assess,a,nextStep]
  | ok unit =>
    cases unit
    obtain ⟨_,_,b,h,_⟩ := (duty_iff ..).mp a
    have before : i.terms.agreed.earlier i.target.born = true := by
      simp only [Moment.before_iff,Moment.through_iff] at b h ⊢
      omega
    cases s : signed i with
    | stop e => simp [assess,a,s,nextStep]
    | ok w =>
      simp only [assess,a,s,nextStep,inspectText,dt,show deadline i .birth = some i.target.born from rfl]
      change status (nextStep (prepare i .birth i.target.born w) (verify i)) =
        status (nextStep (prepare i .transfer i.target.born w) (verify i))
      cases w with
      | words d b c => exact sameForm i .described d b c before
      | onlyLive => exact sameForm i .soleLive {seller:=i.terms.seller} .nominal .live before
      | register d k =>
        cases h : i.entry <;> simp only [prepare,h]
        rename_i e
        split
        · rfl
        split
        · rfl
        split
        · rfl
        split
        · rfl
        exact sameForm i .described {seller:=i.terms.seller,deal:=some d,key:=some e.number}
          .nominal .live before

end Dogma.Cession.Prospect.FutureDescription
