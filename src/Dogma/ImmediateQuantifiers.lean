import Dogma.ImmediateClauseTests
import Dogma.SeriesTrials
set_option autoImplicit false
set_option maxHeartbeats 10500000
set_option maxRecDepth 26000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated Common



theorem varies {i x s v u o}
    (ok : combine i x s ⟨v,.literal⟩=.ok (u,o)) (b : Bool) :
    (∃ p ∈ o.possible, p.refund=b) ↔ o.episode.file.noRetention.allows b=true := by
  obtain ⟨z,a,_,_,_,_,_,_,_,hit,_,_,ne,q⟩ := oneCase _ _ _ _ _ _ ok
  have h (p) : p ∈ o.possible ↔
      ∃ w, Extends o.episode.file w ∧ MayClaim ⟨v,.literal⟩ w p := by
    rw [q p]
    simp only [Public.Realizable,Positions.actual _ _ _ hit]
  constructor
  · rintro ⟨p,g,rfl⟩
    obtain ⟨w,k,r,_⟩ := (h p).mp g
    rw [Bool.eq_iff_iff.mpr r]
    exact k.2.2.2.2.2.2.1
  · intro yes
    obtain ⟨p,hp⟩ : ∃ p, p ∈ o.possible := by
      cases e : o.possible with
      | nil => contradiction
      | cons y ys => exact ⟨y,.head _⟩
    obtain ⟨w,⟨e,f,g,j,k,l,_,m,n,both⟩,_⟩ := (h p).mp hp
    let y := {w with noRetention:=b}
    exact ⟨decideRights ⟨v,.literal⟩ y,(h _).mpr
      ⟨y,⟨e,f,g,j,k,l,yes,m,n,both⟩,(rights_iff ..).mp rfl⟩,rfl⟩

def Both (y : Compared) := y.linkedRegress=.shown ∧ y.linkedRefund=.shown

theorem shown {i x s v u o ys}
    (ok : compareReadings i x s v=.ok (u,o,ys)) {y} (h : y ∈ ys) :
    Both y ↔ s.outcome v=.missed ∧ y.toPayment.refund=true := by
  obtain ⟨_,_,a,b⟩ := heard _ _ _ _ _ _ _ _ ok h
  rw [Both,b,and_self,a]

theorem someVersion {i x s v u o ys}
    (ok : compareReadings i x s v=.ok (u,o,ys)) :
    (∃ y ∈ ys, Both y) ↔ s.outcome v=.missed ∧
      o.episode.file.noRetention.allows true=true := by
  obtain ⟨k,e⟩ := (alternatives ..).mp ok
  rw [← varies k]
  constructor
  · rintro ⟨y,h,b⟩
    obtain ⟨f,c⟩ := (shown ok h).mp b
    exact ⟨f,y.toPayment,(heard _ _ _ _ _ _ _ _ ok h).1,c⟩
  · rintro ⟨f,p,hp,b⟩
    have mem : readingsOf (s.outcome v) p ∈ ys := by rw [e]; exact List.mem_map_of_mem _ hp
    exact ⟨_,mem,(shown ok mem).mpr ⟨f,b⟩⟩

theorem allVersions {i x s v u o ys}
    (ok : compareReadings i x s v=.ok (u,o,ys)) :
    (∀ y ∈ ys, Both y) ↔ s.outcome v=.missed ∧ o.episode.file.noRetention=.yes := by
  obtain ⟨k,e⟩ := (alternatives ..).mp ok
  have ne := ((together_iff ..).mp k).2.2.2.2
  constructor
  · intro all
    obtain ⟨p,hp⟩ : ∃ p, p ∈ o.possible := by
      cases a : o.possible with
      | nil => contradiction
      | cons y ys => exact ⟨y,.head _⟩
    have mem : readingsOf (s.outcome v) p ∈ ys := by rw [e]; exact List.mem_map_of_mem _ hp
    obtain ⟨g,t⟩ := (someVersion ok).mp ⟨_,mem,all _ mem⟩
    have no : ¬ o.episode.file.noRetention.allows false=true := by
      intro r
      obtain ⟨q,hq,b⟩ := (varies k false).mpr r
      have a : readingsOf (s.outcome v) q ∈ ys := by rw [e]; exact List.mem_map_of_mem _ hq
      have y : q.refund=true := ((shown ok a).mp (all _ a)).2
      rw [b] at y
      contradiction
    refine ⟨g,?_⟩
    cases r : o.episode.file.noRetention <;> simp [r,Evidence.allows] at t no ⊢
  · rintro ⟨g,t⟩ y h
    have j := (heard _ _ _ _ _ _ _ _ ok h).1
    exact (shown ok h).mpr ⟨g,congrArg Rights.refund
      ((exactMenu _ _ _ _ _ _ k g t y.toPayment).mp j)⟩

end Dogma.Repeat.Immediate
