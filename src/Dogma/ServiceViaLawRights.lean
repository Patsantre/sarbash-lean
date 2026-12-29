import Dogma.ServiceViaLaw

set_option autoImplicit false




namespace Dogma.ServiceViaLaw
open Replacement InnerGift GiftSeries
open ThirdInKind (Voice Conditions title event referral permission Allowed)

variable {i : Input}



theorem change_iff (h : Accepted i) (allow : Bool) (s : Cession.Share) :
    Cession.change (title i.q) (event i.q) i.q.cut allow = some s ↔
      allow = true ∧ Cession.Split (title i.q) (event i.q).move i.q.f.paid s := by
  have e := h.performed
  have n := paid_bounds _ e
  have cnt : Cession.count (title i.q) (event i.q).cause = i.q.f.paid := by
    rw [paid _ e] at n ⊢
    exact Nat.min_eq_right n.2
  have gate : Cession.Matches (title i.q) (event i.q).move :=
    ⟨rfl,rfl,rfl,rfl,e.1.2.2.symm,e.1.1.symm,h.parties.symm⟩
  have cause := (Cession.Third.performed i.q.f i.q.limits i.q.terms i.q.f.act.uid).mpr e
  have reflTime : i.q.f.act.time.through i.q.f.act.time = true := by simp [Moment.through]
  rw [Cession.change_iff,Cession.Change,cnt]
  exact ⟨fun k => k.2.2.2.2.2.2.2,fun k =>
    ⟨⟨_,rfl,reflTime,h.seen⟩,h.seen,gate,Nat.lt_of_lt_of_le n.1 n.2,rfl,
      (Cession.trigger_iff ..).mp cause.1,n.1,k⟩⟩

theorem law_iff (h : Accepted i) (ok p) :
    law i.q ok = some p ↔ ok = true ∧ Content i.q.f i.q.limits i.q.terms i.q.f.paid p := by
  change (Cession.change (title i.q) (event i.q) i.q.cut ok).map Cession.Third.project = _ ↔ _
  rw [Option.map_eq_some',← moved_iff _ _ _ _ _ (paid_bounds _ h.performed).2]
  simp only [change_iff h,← Cession.split_iff]
  constructor
  · rintro ⟨_,⟨k,rfl⟩,p⟩
    exact ⟨k,p⟩
  exact fun ⟨k,p⟩ => ⟨_,⟨k,rfl⟩,p⟩



theorem service_limits (q) (h : Service q) :
    permit q = true ↔
      q.limits.personalBan = false ∧ q.limits.statutoryBan = false ∧
      q.limits.conditionsDisplaced = false ∧
      (q.f.paid = q.f.bond.units ∨ (q.limits.nonCashRestriction = false ∧
        q.limits.divisible = true ∧ q.limits.greaterBurden = false)) ∧
      q.terms.due = q.f.t.due ∧ separate q.f.bond q.terms = true := by
  obtain ⟨_,o⟩ := h
  simp [permit_iff,LimitsMet,Follows,Divided,o,and_assoc]

def citation (i : Input) : Option Benefit.Statement :=
  if accepted i then some (quote i.q) else none

theorem citation_iff (i z) :
    citation i = some z ↔ Accepted i ∧ Quoted i.q.f i.q.limits i.q.terms z := by
  unfold citation
  split
  · next a =>
    have h := (accepted_iff _).mp a
    have d (p) : (quote i.q).detail = some p ↔ PortionOf i.q.f i.q.limits i.q.terms p := by
      simp only [quote,law_iff h,permit_iff,PortionOf,LimitsMet,and_assoc]
    rw [Option.some.injEq,and_iff_right h]
    exact ⟨fun e => e ▸ (show Quoted _ _ _ (quote i.q) from ⟨rfl,d⟩),
      fun k => sameStatement k.1.symm (sameOption fun p => (d p).trans (k.2 p).symm)⟩
  · next no => simp [← accepted_iff,no]



def documented (i : Input) :=
  accepted i && different i.book && supported i.book i.q.f i.q.reason &&
    (clear i.q.f || attempt i.q) && Benefit.agrees i.q.benefit i.q.f

def Internal (i : Input) :=
  Accepted i ∧ Distinct i.book ∧ Support i.book i.q.f i.q.reason ∧
    (Clear i.q.f ∨ Attempt i.q) ∧ Benefit.Compatible i.q.benefit i.q.f

theorem documented_iff (i) : documented i = true ↔ Internal i := by
  simp only [documented,Internal,Bool.and_eq_true,Bool.or_eq_true,accepted_iff,
    different_iff,support_iff,clear_iff,attempt_iff,Benefit.agrees_iff,and_assoc]

def author (i : Input) : Option (Stage × Benefit.Statement) :=
  if documented i then some (stage i.q,inner i.q .explanation) else none

theorem author_iff (i k z) : author i = some (k,z) ↔
    Internal i ∧ stage i.q = k ∧ Assessment i.q z := by
  unfold author
  split
  · next yes =>
    have h := (documented_iff _).mp yes
    rw [Option.some.injEq,Prod.mk.injEq,and_iff_right h]
    apply and_congr_right
    intro _
    rcases h.2.2.2.1 with c | ⟨w,r,o⟩
    · have n : ¬Attempt i.q := fun ⟨_,_,a⟩ => a.invalid.1 c
      simp only [Assessment,c,n,true_and,false_and,or_false,inner,explained_iff _ _ _ _ c]
    · have t : Attempt i.q := ⟨w,r,o⟩
      simp [inner,Assessment,t,o.invalid.1,o.invalid.2.2.2.2,eq_comm]
  · next no => simp [← documented_iff,no]



theorem intended_iff (i z) : author i = some (.intended,z) ↔
    Accepted i ∧ Distinct i.book ∧ Benefit.Compatible i.q.benefit i.q.f ∧
    Attempt i.q ∧ z = ⟨.unreconciled,none⟩ := by
  rw [author_iff]
  constructor
  · rintro ⟨⟨h,d,s,c,b⟩,k,a⟩
    have t : Attempt i.q := by
      rcases c with v|v
      · cases r : i.q.reason with
        | gift w =>
          rw [r,Support] at s
          have g : InnerGift.fulfills i.q.f w = true :=
            (Bool.and_eq_true ..).mpr ⟨(binds_iff ..).mpr s,(clear_iff _).mpr v⟩
          simp [stage,r,g] at k
        | _ => simp [stage,r] at k
      exact v
    have n : ¬Clear i.q.f := by obtain ⟨_,_,o⟩ := t; exact o.invalid.1
    exact ⟨h,d,b,t,(a.resolve_left (fun e => n e.1)).2⟩
  rintro ⟨h,d,b,t,rfl⟩
  obtain ⟨w,r,o⟩ := t
  have a : Attempt i.q := ⟨w,r,o⟩
  exact ⟨⟨h,d,by rw [r]; exact o.1,.inr a,b⟩,by simp [stage,r,o.invalid.2.1],.inr ⟨a,rfl⟩⟩

theorem given_iff (i z) : author i = some (.given,z) ↔
    Internal i ∧ (∃ w, i.q.reason = .gift w ∧ Bound i.q.f w ∧ Gift i.q.f w.will ∧
      covered i.q.f = 0 ∧ i.q.f.own = none ∧ Coherent i.q.f ∧ Executed i.q.f ∧ Size i.q.f) ∧
    z = ⟨.noTransfer,none⟩ := by
  have g : stage i.q = .given ↔ ∃ w, i.q.reason = .gift w ∧
      InnerGift.fulfills i.q.f w = true := by
    cases r : i.q.reason <;> simp [stage,r]
  rw [show (∃ w, i.q.reason = .gift w ∧ Bound i.q.f w ∧ Gift i.q.f w.will ∧
      covered i.q.f = 0 ∧ i.q.f.own = none ∧ Coherent i.q.f ∧ Executed i.q.f ∧ Size i.q.f) ↔
      stage i.q = .given by simp only [g,InnerGift.gift_iff]]
  by_cases a : Internal i
  · by_cases k : stage i.q = .given
    · obtain ⟨w,_,f⟩ := g.mp k
      have l := (release _ _ i.q.limits i.q.terms f).2.2.2.2
      simp [author,(documented_iff _).mpr a,a,k,inner,l,eq_comm]
    · simp [author_iff,k]
  simp [author_iff,a]


theorem author_detail (i p) :
    (author i).bind (fun z => z.2.detail) = some p ↔
    Internal i ∧ Interest i.q.f ∧ PortionOf i.q.f i.q.limits i.q.terms p := by
  unfold author
  split
  · next a =>
    have t := (documented_iff _).mp a
    rw [and_iff_right t]
    rcases t.2.2.2.1 with c|⟨w,_,o⟩
    · exact authorIssue _ _ _ _ c
    have n : ¬Interest i.q.f := fun e => by
      have gift := o.1.2.2.2.2
      rw [e.1] at gift
      contradiction
    simp [inner,n,o.invalid.2.2.2.2]
  · next no => simp [← documented_iff,no]

def ground (i : Input) : Voice → Prop
  | .citation => Accepted i
  | .author => Internal i ∧ Interest i.q.f

theorem ground_accepted {v} (h : ground i v) : Accepted i := by
  cases v with
  | citation => exact h
  | author => exact h.1.1

def claim (i : Input) : Voice → Option Portion
  | .citation => (citation i).bind (·.detail)
  | .author => (author i).bind (fun z => z.2.detail)

theorem claim_iff (i v p) : claim i v = some p ↔
    ground i v ∧ PortionOf i.q.f i.q.limits i.q.terms p := by
  cases v with
  | author => exact (author_detail ..).trans and_assoc.symm
  | citation =>
    simp only [claim,Option.bind_eq_some,citation_iff,ground]
    constructor
    · rintro ⟨z,⟨h,t⟩,k⟩
      exact ⟨h,(t.2 _).mp k⟩
    rintro ⟨h,k⟩
    have u : citation i = some (quote i.q) := if_pos ((accepted_iff _).mpr h)
    exact ⟨_,(citation_iff ..).mp u,(((citation_iff ..).mp u).2.2 _).mpr k⟩



def verified (i : Input) (v : Voice) (c : Conditions) : Option Portion :=
  if permission i.q c = some true then claim i v else none

theorem verified_iff (i v c p) : verified i v c = some p ↔
    ground i v ∧ LimitsMet i.q ∧ Allowed i.q c ∧
      Content i.q.f i.q.limits i.q.terms i.q.f.paid p := by
  unfold verified
  split
  · next yes =>
    simp only [claim_iff,(ThirdInKind.permission_iff ..).mp yes,
      PortionOf,LimitsMet,true_and,and_assoc]
  · next no => simp [← ThirdInKind.permission_iff,no]

theorem available_iff (i v c) : (∃ p, verified i v c = some p) ↔
    ground i v ∧ LimitsMet i.q ∧ Allowed i.q c := by
  simp only [verified_iff]
  exact ⟨fun ⟨_,g,l,a,_⟩ => ⟨g,l,a⟩, fun ⟨g,l,a⟩ =>
    ⟨_,g,l,a,(moved_iff _ _ _ _ _ (paid_bounds _ (ground_accepted g).performed).2).mp rfl⟩⟩



theorem via387 (i v c p) : verified i v c = some p ↔
    ground i v ∧ ∃ s, Cession.explain (title i.q)
      (Cession.Third.file i.q.f i.q.receipt.uid) i.q.cut (referral i.q c) = .shifted s ∧
      s.source = i.q.receipt.uid ∧ s.atDate = i.q.receipt.time ∧ Cession.Third.project s = p := by
  have a : referral i.q c = some true ↔ LimitsMet i.q ∧ Allowed i.q c := by
    unfold referral
    split <;> rename_i e <;> simp [← permit_iff,e,ThirdInKind.permission_iff]
  rw [verified_iff]
  apply and_congr_right
  intro g
  have h := ground_accepted g
  rw [h.receipt,← (law_iff h true p).trans (and_iff_right rfl)]
  simp only [law,Option.map_eq_some',Cession.explain_iff,a,← Cession.change_iff]
  constructor
  · rintro ⟨l,j,s,u,e⟩
    have m := Cession.immutable _ _ _ _ _ u
    exact ⟨s,⟨⟨l,j⟩,u⟩,m.2.2.2.1,m.2.2.2.2,e⟩
  rintro ⟨s,⟨⟨l,j⟩,u⟩,_,_,e⟩
  exact ⟨l,j,s,u,e⟩

end Dogma.ServiceViaLaw
