import Dogma.ChannelCourse
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


variable {i s q z u ys b k s' z' u' ys' b' k'}
private def Formed (ps : List Path) : Prop :=
  ps=[] ∨ ps=[.refund] ∨ ps=[.repeatRegress] ∨ ps=[.refund,.repeatRegress]

private theorem formed (m : Case i s q z u ys b k) :
    Formed (keep (display s q ys b k)).together := by
  obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := (schedule_iff i s q z u ys b k).mp m
  change Formed (List.filter _ k.available)
  rw [eq]
  unfold Series.joint
  split
  · exact Or.inl rfl
  · generalize covers (gate s q b.letter) = p
    generalize (fun r => k.course.all (fun x => Series.fits (form q (digest s.asOf ys)) x r)) = d
    cases h₁ : d .refund <;> cases h₂ : d .repeatRegress <;>
      cases h₃ : p .refund <;> cases h₄ : p .repeatRegress <;>
      simp [Formed,h₁,h₂,h₃,h₄]

private theorem pathEq {a b} (h : Formed a) (v : Formed b)
    (e : ∀ r, r ∈ a ↔ r ∈ b) : a=b := by
  have f := e .refund
  have g := e .repeatRegress
  rcases h with h|h|h|h <;> rcases v with v|v|v|v <;> simp_all



theorem invariant (a : Case i s q z u ys b k) (w : Case i s' q z' u' ys' b' k')
    (g : Fixed q s ys s' ys') (outside : k.course.map context=k'.course.map context) :
    keep (display s q ys b k)=keep (display s' q ys' b' k') := by
  have e := sameItems a w g outside
  have paths := pathEq (formed a) (formed w) (fun r => by rw [common a,common w,e])
  have v := (gate_unchanged a w g).1
  simp only [keep,display] at e paths ⊢
  rw [v,e,paths]

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
