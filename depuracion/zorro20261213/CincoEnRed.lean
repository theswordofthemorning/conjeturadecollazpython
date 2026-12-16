/- Un descenso del lado y por cuatro intermediarios de índice mayor. -/
import RedHuellas
namespace CincoEnRed
open Salidas Copa RedHuellas TerminalesHuella InduccionAisladas

private theorem fin3189115 : Hoja 3189115 3189115 := by
  exact ⟨mismo _,(clase (by decide)).mpr (Or.inr ⟨by decide,7175511,⟨2,797279,by decide,by decide,by decide⟩,by decide⟩)⟩
private theorem izq0 : Hojas 24 11339075 3189115 := by
  refine ⟨0,by decide,?_⟩
  rw [show iterar 0 11339075=11339075 by decide]
  apply FechasTerminales.paso (b:=5669537) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,25512921,⟨2,2834769,by decide,by decide,by decide⟩,by decide⟩)))
  apply FechasTerminales.paso (b:=4252153) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=3189115) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  exact fin3189115
private theorem der0 : Hojas 24 4783673 3189115 := by
  refine ⟨0,by decide,?_⟩
  rw [show iterar 0 4783673=4783673 by decide]
  apply FechasTerminales.paso (b:=3189115) (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))
  exact fin3189115
private theorem enlace0 : Red 2097152 24 11339075 4783673 :=
  .unir (.hoja (l:=1259897) (by decide) (Or.inl rfl) izq0)
    (.vuelta (.hoja (l:=531519) (by decide) (Or.inl rfl) der0))

private theorem fin10763263 : Hoja 10763263 10763263 := by
  exact ⟨mismo _,(clase (by decide)).mpr (Or.inr ⟨by decide,620664039,⟨10,10511,by decide,by decide,by decide⟩,by decide⟩)⟩
private theorem izq1 : Hojas 24 102051677 10763263 := by
  refine ⟨0,by decide,?_⟩
  rw [show iterar 0 102051677=102051677 by decide]
  apply FechasTerminales.paso (b:=76538758) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=38269379) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=19134689) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,86106105,⟨2,9567345,by decide,by decide,by decide⟩,by decide⟩)))
  apply FechasTerminales.paso (b:=14351017) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=10763263) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  exact fin10763263
private theorem der1 : Hojas 24 16144895 10763263 := by
  refine ⟨0,by decide,?_⟩
  rw [show iterar 0 16144895=16144895 by decide]
  apply FechasTerminales.paso (b:=10763263) (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))
  exact fin10763263
private theorem enlace1 : Red 2097152 24 102051677 16144895 :=
  .unir (.hoja (l:=1259897) (by decide) (Or.inr rfl) izq1)
    (.vuelta (.hoja (l:=1793877) (by decide) (Or.inl rfl) der1))

private theorem fin62136487 : Hoja 62136487 62136487 := by
  exact ⟨mismo _,(clase (by decide)).mpr (Or.inr ⟨by decide,209710647,⟨3,7767061,by decide,by decide,by decide⟩,by decide⟩)⟩
private theorem izq2 : Hojas 24 16144895 62136487 := by
  refine ⟨20,by decide,?_⟩
  rw [show iterar 20 16144895=220929731 by decide]
  apply FechasTerminales.paso (b:=110464865) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,497091897,⟨2,55232433,by decide,by decide,by decide⟩,by decide⟩)))
  apply FechasTerminales.paso (b:=82848649) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=62136487) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  exact fin62136487
private theorem der2 : Hojas 24 124272974 62136487 := by
  refine ⟨0,by decide,?_⟩
  rw [show iterar 0 124272974=124272974 by decide]
  apply FechasTerminales.paso (b:=62136487) (Or.inl ⟨by decide,rfl⟩)
  exact fin62136487
private theorem enlace2 : Red 2097152 24 16144895 124272974 :=
  .unir (.hoja (l:=1793877) (by decide) (Or.inl rfl) izq2)
    (.vuelta (.hoja (l:=1534234) (by decide) (Or.inr rfl) der2))

private theorem fin6305535 : Hoja 6305535 6305535 := by
  exact ⟨mismo _,(clase (by decide)).mpr (Or.inr ⟨by decide,161603991,⟨8,24631,by decide,by decide,by decide⟩,by decide⟩)⟩
private theorem izq3 : Hojas 24 124272974 6305535 := by
  refine ⟨24,by decide,?_⟩
  rw [show iterar 24 124272974=318857681 by decide]
  apply FechasTerminales.paso (b:=239143261) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=179357446) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=89678723) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=44839361) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,201777129,⟨2,22419681,by decide,by decide,by decide⟩,by decide⟩)))
  apply FechasTerminales.paso (b:=33629521) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=25222141) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=18916606) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=9458303) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=6305535) (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))
  exact fin6305535
private theorem der3 : Hojas 24 159428837 6305535 := by
  refine ⟨5,by decide,?_⟩
  rw [show iterar 5 159428837=44839361 by decide]
  apply FechasTerminales.paso (b:=33629521) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=25222141) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=18916606) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=9458303) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=6305535) (Or.inr (Or.inr (Or.inl ⟨by decide,by decide⟩)))
  exact fin6305535
private theorem enlace3 : Red 2097152 24 124272974 159428837 :=
  .unir (.hoja (l:=1534234) (by decide) (Or.inr rfl) izq3)
    (.vuelta (.hoja (l:=1968257) (by decide) (Or.inr rfl) der3))

private theorem fin17044171 : Hoja 17044171 17044171 := by
  exact ⟨mismo _,(clase (by decide)).mpr (Or.inr ⟨by decide,38349387,⟨2,4261043,by decide,by decide,by decide⟩,by decide⟩)⟩
private theorem izq4 : Hojas 24 159428837 17044171 := by
  refine ⟨21,by decide,?_⟩
  rw [show iterar 21 159428837=121202993 by decide]
  apply FechasTerminales.paso (b:=90902245) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=68176684) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=34088342) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=17044171) (Or.inl ⟨by decide,rfl⟩)
  exact fin17044171
private theorem der4 : Hojas 24 121202993 17044171 := by
  refine ⟨0,by decide,?_⟩
  rw [show iterar 0 121202993=121202993 by decide]
  apply FechasTerminales.paso (b:=90902245) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=68176684) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=34088342) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=17044171) (Or.inl ⟨by decide,rfl⟩)
  exact fin17044171
private theorem enlace4 : Red 2097152 24 159428837 121202993 :=
  .unir (.hoja (l:=1968257) (by decide) (Or.inr rfl) izq4)
    (.vuelta (.hoja (l:=1496333) (by decide) (Or.inr rfl) der4))

private theorem fin44991 : Hoja 44991 44991 := by
  exact ⟨mismo _,(clase (by decide)).mpr (Or.inr ⟨by decide,512487,⟨6,703,by decide,by decide,by decide⟩,by decide⟩)⟩
private theorem izq5 : Hojas 24 121202993 44991 := by
  refine ⟨15,by decide,?_⟩
  rw [show iterar 15 121202993=8089325 by decide]
  apply FechasTerminales.paso (b:=6066994) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=3033497) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=2275123) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=1137561) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,5119029,⟨2,568781,by decide,by decide,by decide⟩,by decide⟩)))
  apply FechasTerminales.paso (b:=853171) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=426585) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,1919637,⟨2,213293,by decide,by decide,by decide⟩,by decide⟩)))
  apply FechasTerminales.paso (b:=319939) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=159969) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,719865,⟨2,79985,by decide,by decide,by decide⟩,by decide⟩)))
  apply FechasTerminales.paso (b:=119977) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=89983) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=44991) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,1537461,⟨7,703,by decide,by decide,by decide⟩,by decide⟩)))
  exact fin44991
private theorem der5 : Hojas 24 1198415 44991 := by
  refine ⟨9,by decide,?_⟩
  rw [show iterar 9 1198415=1706339 by decide]
  apply FechasTerminales.paso (b:=853169) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,3839265,⟨2,426585,by decide,by decide,by decide⟩,by decide⟩)))
  apply FechasTerminales.paso (b:=639877) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=479908) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=239954) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=119977) (Or.inl ⟨by decide,rfl⟩)
  apply FechasTerminales.paso (b:=89983) (Or.inr (Or.inl ⟨by decide,by decide,by decide⟩))
  apply FechasTerminales.paso (b:=44991) (Or.inr (Or.inr (Or.inr ⟨by decide,by decide,rfl,1537461,⟨7,703,by decide,by decide,by decide⟩,by decide⟩)))
  exact fin44991
private theorem enlace5 : Red 2097152 24 121202993 1198415 :=
  .unir (.hoja (l:=1496333) (by decide) (Or.inr rfl) izq5)
    (.vuelta (.hoja (l:=14795) (by decide) (Or.inr rfl) der5))

theorem izquierda : BajaIndice 1259897 2097152 24 11339075 :=
  ⟨531519,_,by decide,Or.inl rfl,enlace0⟩

theorem derecha : BajaIndice 1259897 2097152 24 102051677 :=
  ⟨14795,_,by decide,Or.inr rfl,
   .unir enlace1 (.unir enlace2 (.unir enlace3 (.unir enlace4 enlace5)))⟩

theorem pareja (h : ∀ m, m<1259897 → Ambos m) : Ambos 1259897 :=
  ⟨descenso izquierda h,descenso derecha h⟩

#print axioms izquierda
#print axioms derecha
#print axioms pareja
end CincoEnRed
