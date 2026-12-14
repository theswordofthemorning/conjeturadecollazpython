/- Dos conclusiones condicionales. SubespaciosFijos se demuestra por
   escrito. CotaRhin sólo aparece al especializar a ciclos. -/
import AhorroSubespacios
import GirosSinExcepcion
namespace Camaleonas.Subespacios
open Salidas

theorem separacion_orbitas (hS : SubespaciosFijos) (a : ℕ) (ha : 0<a) :
    ∃ E : ℕ, ∀ {x y b n : ℕ}, 0<x → 0<y → x<2^b → y<2^b →
      iterar n x≠iterar n y → a*(n/b).log2≤desacuerdos n x y+E :=
  dos_origenes (prefijos hS) ha

theorem separacion_giros (hS : SubespaciosFijos) (hR : CotaRhin) (a : ℕ) (ha : 0<a) :
    ∃ E : ℕ, ∀ {n x h : ℕ}, CicloPropio n x → 0<h → h<n →
      a*n.log2 ≤ desacuerdos n x (iterar h x)+E :=
  todos_los_giros (prefijos hS) hR ha

#print SubespaciosFijos
#check separacion_orbitas
#check separacion_giros
#print axioms separacion_orbitas
#print axioms separacion_giros
end Camaleonas.Subespacios
