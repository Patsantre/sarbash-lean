import Dogma.SetoffLane
set_option autoImplicit false
namespace Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart.Lane

def plans (v : Reading) (s : Size) (f : Form) :=
  (options v s (.preparing (sample f))).filter (fun p => known v (text f 0) p.role)

def select (v : Reading) (s : Size) (f : Form) (n : Nat) :=
  (proposed v s (sample f) n).filter (fun p => known v (text f 0) p.role)

theorem select_iff (v s f n p) : p ∈ select v s f n ↔ p ∈ plans v s f ∧ p.balance.net=n := by
  simp only [select,plans,List.mem_filter,bySum]
  exact ⟨fun ⟨⟨m,n⟩,a⟩ => ⟨⟨m,a⟩,n⟩,fun ⟨⟨m,a⟩,n⟩ => ⟨⟨m,n⟩,a⟩⟩

theorem realize (v s f n k cut p) :
    answer v (text f n) k p ∈ records v s (delivered (text f n) k) cut ↔
    answer v (text (sample f) n) k p ∈ report v (delivered (text (sample f) n) k) .sent s cut ∧
      known v (text f 0) p.role=true := by
  rw [records,List.mem_filter]
  rfl

theorem plans_iff (v s f p) : p ∈ plans v s f ↔
    ∃ n k cut, f.planned.earlier k=true ∧
      answer v (text f n) k p ∈ records v s (delivered (text f n) k) cut := by
  simp only [plans,List.mem_filter,preparation,realize]
  exact ⟨by rintro ⟨⟨n,k,c,t,a⟩,b⟩; exact ⟨n,k,c,t,a,b⟩,
    by rintro ⟨n,k,c,t,a,b⟩; exact ⟨⟨n,k,c,t,a⟩,b⟩⟩

theorem sendExactly (v s f n p) : p ∈ select v s f n ↔
    p.balance.net=n ∧ ∃ k cut, f.planned.earlier k=true ∧
      answer v (text f n) k p ∈ records v s (delivered (text f n) k) cut := by
  rw [select_iff]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨a,b⟩ := List.mem_filter.mp u
    obtain ⟨_,k,c,t,r⟩ := (dispatch ..).mp (actualSum a)
    exact ⟨rfl,k,c,t,(realize ..).mpr ⟨r,b⟩⟩
  · rintro ⟨a,k,c,t,r⟩
    exact ⟨(plans_iff ..).mpr ⟨n,k,c,t,r⟩,a⟩

theorem before (v s f p) (h : p∈plans v s f) :
    ∃ t, f.delegated=some t ∧ t.frame.proposal.time.through f.planned=true ∧
    Foreign.Proper t ∧ Foreign.Cause v.parties t p.role ∧
    (∀ a ∈ f.paid, a.time.earlier t.frame.proposal.time=true) := by
  obtain ⟨t,d,k⟩ := (known_iff ..).mp (List.mem_filter.mp h).2
  exact ⟨t,d,k.1,k.2.2.2.2.1,k.2.2.2.2.2.1,k.2.1⟩

theorem balances (v s f p) (h : p ∈ plans v s f) :
    p.balance.left+p.balance.net+p.balance.cash=f.original.units ∧
    p.balance.counter+p.balance.net=f.active.b.units :=
  (sameDocument (actualSum (List.mem_filter.mp h).1)).2.2


theorem retained (v s f n p) (h : p ∈ Apart.select v s f n) : p ∈ select v s f n := by
  obtain ⟨a,k,c,t,q⟩ := (Apart.sendExactly ..).mp h
  exact (sendExactly ..).mpr ⟨a,k,c,t,keep _ _ _ _ _ q⟩

theorem fixed (v s f p) (h : p∈plans v s f) :
    ∃ t, f.delegated=some t ∧ Unchanged f.planned t ∧
      Foreign.Proper t ∧ Foreign.Cause v.parties t p.role := by
  obtain ⟨t,d,k⟩ := (known_iff ..).mp (List.mem_filter.mp h).2
  exact ⟨t,d,identity _ _ _ _ _ _ k,k.2.2.2.2.1,k.2.2.2.2.2.1⟩

end Dogma.Offset.Delegated.Terms.Prospect.Draft.Apart.Lane
