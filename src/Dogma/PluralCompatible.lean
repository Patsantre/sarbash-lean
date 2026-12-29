import Dogma.PluralEarlier
set_option autoImplicit false
set_option maxHeartbeats 4450000
namespace Dogma.Plural.External.Schedule
open Active

theorem tighter (x d k a b) (h : bounds x d k=some (a,b)) :
    ∃ n,ticks x.c d k=some n ∧ Valid x ∧ ∀ z, World x z →
      a≤left x d k n z ∧ left x d k n z≤b := by
  obtain ⟨v,n,t,rfl,rfl⟩ := (External.range ..).mp h
  refine ⟨n,t,v,fun z r => ?_⟩
  have l := lower _ _ _ (respects _ _ d k r)
  have u := upper _ _ _ (respects _ _ d k r)
  unfold left
  omega

theorem identical (x d k a) (h : outsideBalance x d k=some a) :
    balance x d k=some a := by
  unfold outsideBalance at h
  split at h
  · rename_i e
    cases h
    obtain ⟨v,n,t,_⟩ := (sufficient ..).mp e
    exact (remaining ..).mpr ⟨n,t,v,fun z g =>
      (enough _ _ _ _ t v).mp e _ (respects x z d k g)⟩
  obtain ⟨u,b,rfl⟩ := Option.map_eq_some'.mp h
  obtain ⟨n,t,v,w⟩ := tighter _ _ _ _ _ (exactRange _ _ _ _ b)
  exact (remaining ..).mpr ⟨n,t,v,fun z g => Nat.le_antisymm (w z g).2 (w z g).1⟩

theorem samePart (x d k f a) (g : Portion.read x d k f=some a) : watch x d k f=some a := by
  obtain ⟨v,n,t,u⟩ := (Portion.characterized ..).mp g
  exact (contribution ..).mpr ⟨n,t,v,fun z h => u _ (respects x z d k h)⟩

theorem sameDemand (x d k m b) (g : External.ask x d k m=some b) : ask x d k m=some b := by
  cases b
  · obtain ⟨a,b,e,r⟩ := (negative ..).mp g
    obtain ⟨n,t,v,w⟩ := tighter _ _ _ _ _ e
    refine (claim ..).mpr ⟨⟨n,t⟩,v,fun z h => ?_⟩
    rw [←entitled,may,t]
    have j := (w _ h).2
    rcases r with r|r
    · simp [r]
    simp [Option.any,show ¬m≤left x d k n z from by omega]
  obtain ⟨u,l,p,r,s,n,t,vs⟩ := (filed ..).mp g
  exact (positive ..).mpr ⟨s,fun z h => ⟨u,l,p,r,n,t,vs _ (respects _ _ _ _ h)⟩⟩

theorem sameGroup (x ds k m b) (g : External.jointAsk x ds k m=some b) :
    jointAsk x ds k m=some b := by
  unfold External.jointAsk at g
  split at g
  · rename_i a
    cases g
    simp only [Bool.and_eq_true,List.all_eq_true,Option.isSome_iff_exists] at a
    have t (i) (e : i∈ds) := sameDemand _ _ _ _ _ (a.2 i e).choose_spec
    have p : groupReady x ds k=true := by
      simp only [groupReady,Bool.and_eq_true,List.all_eq_true,Option.isSome_iff_exists]
      exact ⟨a.1,fun d m => ((claim ..).mp (t d m)).1⟩
    have u : Valid x := by
      cases ds with
      | nil => simp [List.isEmpty] at a
      | cons d ds => exact ((claim ..).mp (t d (.head _))).2.1
    rw [jointAsk,if_pos p,exactly]
    refine ⟨u,fun z y => ?_⟩
    have e (i) (b : i∈ds) : may x i k m z=(External.ask x i k m==some true) := by
      obtain ⟨c,h⟩ := a.2 i b
      have r := ((claim ..).mp (sameDemand _ _ _ _ _ h)).2.2 z y
      rw [←entitled] at r
      cases c <;> cases t : may x i k m z <;> simp [h,t] at r ⊢
    have q : ∀ ys : List Person,(∀ d∈ys,d∈ds) →
        (ys.all fun d => may x d k m z)=(ys.all fun d => External.ask x d k m==some true) := by
      intro ys h
      induction ys with
      | nil => rfl
      | cons d ys ih =>
        rw [List.all_cons,List.all_cons,e d (h d (.head _)),ih (fun i k => h i (.tail _ k))]
    rw [q ds (fun _ g => g)]
  contradiction

theorem oldTarget (x d k u) (g : External.addressNow x d k=some u) :
    addressNow x d k=some u := by
  obtain ⟨h,⟨a,b,j,s⟩,r⟩ := (availableTarget ..).mp g
  obtain ⟨n,t,v,w⟩ := tighter _ _ _ _ _ j
  refine (addressable ..).mpr ⟨n,t,v,fun z y => ⟨h,?_,?_⟩⟩
  · have f := (w _ y).1
    unfold left at f
    omega
  obtain ⟨ys,m,_,_,b⟩ := y
  rw [b,atEnd,trace]
  have self := (Order.histories ..).mp (Order.existsOrder x.asOf ys)
  unfold nextPayee at r
  split at r
  · rename_i c
    rw [noNew _ _ _ _ _ _ _ c m self]
    exact Option.some.inj r
  rw [restrict]
  exact ((Window.fixedAddress ..).mp r).2 _ (thenAllowed _ _ _ _ _ _ m self)
end Dogma.Plural.External.Schedule
