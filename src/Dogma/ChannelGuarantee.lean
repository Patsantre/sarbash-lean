import Dogma.ChannelStability
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)




def certifies (ts : List Decision) (p : Path) :=
  !ts.isEmpty && ts.all (fun t => decide (p ∈ t.together))

def inquire (i s q) (p : Path) :=
  (examine i s q).2.map fun x => (x.1,x.2.map (fun ts => certifies ts p))

theorem allWays (ts p) : certifies ts p=true ↔
    ts≠[] ∧ ∀ t ∈ ts, p ∈ t.together := by
  cases ts <;> simp [certifies,List.all_eq_true,List.isEmpty]

theorem assured (i s q u p) :
    (inquire i s q p=.ok (u,.ok true)) ↔
      (∃ z ys b k, Case i s q z u ys b k) ∧
      (∀ z ys b k, Case i s q z u ys b k →
        ∀ x ∈ (keep (display s q ys b k)).expenses, ReturnToDebtor.Choice.Open x p) := by
  constructor
  · intro h
    unfold inquire at h
    cases e : (examine i s q).2 with
    | error err => simp [e,Except.map] at h
    | ok data =>
      rcases data with ⟨v,y⟩
      cases y with
      | error err => simp [e,Except.map] at h
      | ok ts =>
        simp only [e,Except.map,Except.ok.injEq,Prod.mk.injEq,allWays] at h
        rcases h with ⟨rfl,h1,h2⟩
        constructor
        · cases ts with
          | nil => exact (h1 rfl).elim
          | cons t rest =>
            obtain ⟨z,ys,b,k,a,_⟩ := (criterion i s q v t).mp ⟨_,e,by simp⟩
            exact ⟨z,ys,b,k,a⟩
        · intro z ys b k m
          apply (common m p).mp
          obtain ⟨vs,he,mem⟩ := (criterion i s q v _).mpr ⟨z,ys,b,k,m,rfl⟩
          rw [e] at he
          cases he
          exact h2 _ mem
  · rintro ⟨⟨z,ys,b,k,m⟩,g⟩
    obtain ⟨ts,e,x⟩ := (criterion i s q u _).mpr ⟨z,ys,b,k,m,rfl⟩
    have a : certifies ts p=true := by
      apply (allWays ts p).mpr
      refine ⟨fun hn => ?_,?_⟩
      · simp [hn] at x
      · intro t mem
        obtain ⟨z',ys',b',k',w,rfl⟩ := (criterion i s q u t).mp ⟨ts,e,mem⟩
        exact (common w p).mpr (g _ _ _ _ w)
    simp [inquire,e,Except.map,a]

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
