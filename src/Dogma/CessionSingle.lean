import Dogma.FactoryRoster
set_option autoImplicit false
namespace Dogma.Cession.Prospect

theorem oneName {a xs x stamp seen} (ok : Selected a xs x .one stamp seen) :
    x∈xs ∧ Within a x ∧ ∀ y∈xs, Within a y → x=y := by
  obtain ⟨_,_,i,p,k⟩ := ok
  exact ⟨i,p,by simpa using k⟩



theorem stable {a d xs x t u b c z f y j k v w h}
    (left : snapshot a d xs x .one t u b c=some z)
    (right : snapshot f d xs y .one j k v w=some h) :
    x=y := by
  obtain ⟨s,_,_,_,_,p,_⟩ := (snapshot_iff ..).mp left
  obtain ⟨r,_,_,_,_,q,_⟩ := (snapshot_iff ..).mp right
  obtain ⟨ix,hx,mx⟩ := oneName p
  obtain ⟨iy,hy,my⟩ := oneName q
  obtain ⟨i,l⟩ := (stock_iff ..).mp ix
  obtain ⟨o,n⟩ := (stock_iff ..).mp iy
  have split : y.born.through s=true ∨ x.born.through r=true := by
    simp only [Moment.through_iff] at l n ⊢
    omega
  rcases split with p|p
  · exact mx y ((stock_iff ..).2 ⟨o,p⟩) hy
  · exact (my x ((stock_iff ..).2 ⟨i,p⟩) hx).symm

theorem whenFixed {a d xs x t u id f k b c z}
    (ok : snapshot a d xs x (.byEntry id f k) t u b c=some z) :
    id=x.right.b.key ∧ f.through z.acquired.date=true ∧
    k.earlier f=false ∧ k.through u=true := by
  obtain ⟨s,_,_,_,_,⟨_,_,_,_,i⟩,_,_,h⟩ := (snapshot_iff ..).mp ok
  simp at i
  rw [h]
  obtain ⟨_,_,⟨key,rfl,rfl⟩,p,q,w⟩ := i
  exact ⟨key,q,p,w⟩
end Dogma.Cession.Prospect
