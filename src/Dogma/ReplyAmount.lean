import Dogma.ReplyDocket



set_option autoImplicit false
namespace Dogma.Secondary.Correspondence
open Means Means.Instant Means.Instant.Presentation Offset

def Eligible (v : View) (w : Clock) (a : Series) (c : Choice) (z : Nat) :=
  let b := Prefix.residual a.file
  let t := a.demand.time
  Known b c ∧ c.path.owns=true ∧ ∃ s m k,
    Trace.Admissible (Register.through b.entries t) ∧
    Quota.Follows v.quota v.law b c.path {} (Register.through b.entries t) s ∧
    Course b.facts.principal.b.units (price w a) (Register.used s b.facts.principal.b.key) 0 m m ∧
    let u : Means := ⟨Quota.availableNow v.quota v.repeatRule v.law b.facts t s c.path,
      debit b.facts.principal.b b.bank t c.path.owns c.accessNow
        (Register.room s b.facts.principal),k⟩
    admissible u=true ∧ min b.relation.bound (access v.treatment m (union u))=z

theorem calculation (x v w a) (ok : Well x a) (c z) :
    (∃ r,(c,.found r)∈rows v w a ∧ r.maySeek.allows z=true) ↔ Eligible v w a c z := by
  let b := Prefix.residual a.file
  let t := a.demand.time
  obtain ⟨lim,sep⟩ := ceiling _ _ w ok
  constructor
  · rintro ⟨r,member,can⟩
    obtain ⟨k,y⟩ := (available ..).mp member
    cases j : Quota.account v.quota v.law b t c.path with
    | none =>
      change opinion v b t _ c=_ at y
      simp [opinion,j] at y
    | some s =>
      change opinion v b t _ c=_ at y
      cases owns : c.path.owns <;> simp [opinion,j,owns] at y
      subst r
      have limit := (Quota.safeAccount _ _ _ _ _ _ j sep).1
      simp only [report] at can
      obtain ⟨m,l,d,h,p⟩ := (amounts_iff _ _ _ _ _ _ _ _ lim limit).mp can
      obtain ⟨ad,g⟩ := (Quota.account_iff ..).mp j
      exact ⟨k,owns,s,m,l,ad,g,d,h,p⟩
  · rintro ⟨k,owns,s,m,l,ad,g,d,h,p⟩
    have j := (Quota.account_iff v.quota v.law b t c.path s).mpr ⟨ad,g⟩
    have limit := (Quota.safeAccount _ _ _ _ _ _ j sep).1
    refine ⟨report v b t (price w a) c s,(available ..).mpr ⟨k,?_⟩,?_⟩
    · change opinion v b t _ c=_
      simp [opinion,j,owns]
    · simp only [report]
      exact (amounts_iff _ _ _ _ _ _ _ _ lim limit).mpr ⟨m,l,d,h,p⟩

def question (x : Start) (v : View) (w : Clock) (a : Series) : Option Evidence := do
  let rs ← evaluate x v w a
  if rs.any (fun y => y.2==.journalGap) then none else
    some (Evidence.conclude (allAmounts rs) (answerAt a.demand.what.amount))

theorem noGap (rs : List (Choice × Opinion)) :
    (rs.any fun y => y.2==.journalGap)=false ↔ NoGap rs := by
  have b (u : Bool) : u=false ↔ ¬u=true := by cases u <;> decide
  rw [b,List.any_eq_true]
  constructor
  · intro h c m
    exact h ⟨_,m,by simp⟩
  · rintro h ⟨⟨c,o⟩,m,e⟩
    have j : o=Opinion.journalGap := (beq_iff_eq ..).mp e
    exact h c (j ▸ m)

theorem response (x v w a r) :
    question x v w a=some r ↔ Well x a ∧ NoGap (rows v w a) ∧
      Evidence.conclude (allAmounts (rows v w a)) (answerAt a.demand.what.amount)=r := by
  cases u : acceptable x a <;> cases k : (rows v w a).any (fun y => y.2==.journalGap) <;>
    simp [question,evaluate,u,←fit,←noGap,k,Option.bind,-List.any_eq_true]

theorem outcomes (x v w a r) (h : question x v w a=some r) (yes : Bool) :
    let b := Prefix.residual a.file
    r.allows yes=true ↔
      (yes=false ∧ ∃ c s, Known b c ∧ c.path.owns=false ∧
        Quota.account v.quota v.law b a.demand.time c.path=some s) ∨
      (∃ c z, Eligible v w a c z ∧ answerAt a.demand.what.amount z=yes) := by
  obtain ⟨ok,_,rfl⟩ := (response ..).mp h
  have p : 0<a.demand.what.amount := ok.1.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1
  let b := Prefix.residual a.file
  rw [Evidence.conclude_iff]
  constructor
  · rintro ⟨n,u,e⟩
    obtain ⟨⟨c,o⟩,m,l⟩ := Joint.collect.mp u
    cases o with
    | journalGap => simp [atoms] at l
    | absent actual =>
      have z : n=0 := by simpa [atoms] using l
      obtain ⟨k,y⟩ := (available ..).mp m
      change opinion v b a.demand.time _ c=_ at y
      cases j : Quota.account v.quota v.law b a.demand.time c.path <;>
        cases owns : c.path.owns <;> simp [opinion,j,owns] at y
      exact .inl ⟨by rw [←e,z];simp [answerAt];omega,c,_,k,owns,j⟩
    | found ans =>
      obtain ⟨z,k,q⟩ := (ends_iff ans.maySeek _ _).mp ⟨n,l,e⟩
      exact .inr ⟨c,z,(calculation _ _ _ _ ok _ _).mp ⟨ans,m,k⟩,q⟩
  · rintro (⟨rfl,c,s,k,owns,j⟩|⟨c,z,r,q⟩)
    · have m := (available v w a c (.absent (observed b.facts s))).mpr
        ⟨k,by simp [opinion,j,owns,b]⟩
      exact ⟨0,Joint.collect.mpr ⟨_,m,by simp [atoms]⟩,by simp [answerAt];omega⟩
    · obtain ⟨r,m,k⟩ := (calculation _ _ _ _ ok _ _).mpr r
      obtain ⟨n,l,e⟩ := (ends_iff r.maySeek _ _).mpr ⟨z,k,q⟩
      exact ⟨n,Joint.collect.mpr ⟨_,m,l⟩,e⟩
end Dogma.Secondary.Correspondence
