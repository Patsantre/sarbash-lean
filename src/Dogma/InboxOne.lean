import Dogma.InboxReport
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)


theorem trivialBound (t v y) : ∃ bound, fitsAt (marks t v [y]) bound := by
  cases h : act t y.original v with
  | none => exact ⟨none,by simp [fitsAt,Bundle.Standard.marks,h]⟩
  | some a =>
    cases p : Bundle.grade v y with
    | false => exact ⟨none,by simp [fitsAt,Bundle.Standard.marks,h,p,Bundle.Standard.within,Option.any]⟩
    | true => exact ⟨some a.time,by simp [fitsAt,Bundle.Standard.marks,h,p,
        Bundle.Standard.within,Option.any,Moment.through_iff]⟩

theorem singleton (t m l) :
    Agrees t m l ↔ ∃ y, Bundle.Choices t m y ∧ digest t [y]=l := by
  constructor
  · rintro (⟨n,a,k,rfl⟩|⟨r,n,a,b,k,f,rfl⟩)
    · refine ⟨⟨m,a,false⟩,⟨rfl,k,?_⟩,?_⟩
      · simp [timely,act,n,Evidence.allows]
      · simp [digest,on,Bundle.Standard.marks,act,n,firstMark,tick,pos,Bundle.grade]
    · refine ⟨⟨m,a,b⟩,⟨rfl,k,?_⟩,?_⟩
      · simpa [timely,act,n] using f
      · simp [digest,on,Bundle.Standard.marks,act,n,firstMark,tick,pos,Bundle.grade]
  · rintro ⟨⟨a,p,q⟩,⟨h,b,c⟩,rfl⟩
    change a=m at h
    subst a
    cases n : arrival t m with
    | none =>
      refine Or.inl ⟨n,p,b,?_⟩
      simp [digest,on,Bundle.Standard.marks,act,n,firstMark,tick,pos,Bundle.grade]
    | some r =>
      refine Or.inr ⟨r,n,p,q,b,?_,?_⟩
      · simpa [timely,act,n] using c
      · simp [digest,on,Bundle.Standard.marks,act,n,firstMark,tick,pos,Bundle.grade]

theorem possible_iff (s : Packet) (l) (atMost : (known s.asOf s.mail).length≤1) :
    Possible s l ↔ full s=true ∧ ∃ ys, Admissible s ys ∧ digest s.asOf ys=l := by
  simp only [Possible,full,Bool.and_eq_true,beq_iff_eq,Admissible,and_assoc]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  cases e : known s.asOf s.mail with
  | nil =>
    constructor
    · rintro (⟨_,rfl⟩|⟨m,h,_⟩)
      · exact ⟨[],.nil,(fun v => ⟨none,by simp [fitsAt,Bundle.Standard.marks]⟩),rfl⟩
      · contradiction
    · rintro ⟨ys,al,_,rfl⟩
      cases al
      exact Or.inl ⟨rfl,rfl⟩
  | cons m ms =>
    cases ms with
    | nil =>
      constructor
      · rintro (⟨h,_⟩|⟨m',e',g⟩)
        · contradiction
        obtain ⟨rfl,_⟩ := List.cons.inj e'
        obtain ⟨y,h,rfl⟩ := (singleton ..).mp g
        exact ⟨[y],.cons h .nil,(fun v => trivialBound _ v y),rfl⟩
      · rintro ⟨ys,al,_,rfl⟩
        cases al with
        | cons h g =>
          cases g
          exact Or.inr ⟨m,rfl,(singleton ..).mpr ⟨_,h,rfl⟩⟩
    | cons =>
      rw [e,List.length_cons,List.length_cons] at atMost
      omega

theorem conservative (i) (s : Packet) (q u b k) (atMost : (known s.asOf s.mail).length≤1) :
    Admitted i s q u b k ↔ ∃ z ys, Accepted i s q z u ys b k := by
  rw [listed_iff,possible_iff _ _ atMost]
  constructor
  · rintro ⟨c,f,⟨p,ys,g,d⟩,x,m⟩
    obtain ⟨z,a,r,v,j,l,rfl⟩ := (checked ..).mp ((records ..).mp f)
    refine ⟨z,ys,(accepted_iff ..).mpr ⟨⟨c,r,v,j,l,rfl⟩,p,g,?_,m⟩⟩
    unfold packetAt
    rw [d]
    cases b
    simp only [test,Hearing.mk.injEq,true_and]
    exact x
  · rintro ⟨z,ys,h⟩
    obtain ⟨⟨c,r,p,f,l,e⟩,g,a,rfl,v⟩ := (accepted_iff ..).mp h
    exact ⟨c,(records ..).mpr ((checked ..).mpr ⟨z,u.duty,r,p,f,l,e⟩),
      ⟨g,ys,a,rfl⟩,rfl,v⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox
