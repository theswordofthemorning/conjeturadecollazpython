/- Para cada fecha natural hay códigos elegidos derechos arbitrariamente
   grandes cuya primera hoja de código menor aparece en esa fecha. -/
import ParametrosCodigo
import SalidaBloques
namespace FechaElegida
open Salidas TerminalesHuella InduccionImpares PrimerCodigo BloquesCodigo
open EntrarBloques SalidaBloques ParametrosCodigo
variable {p r k v t u H : Nat}

theorem inferior (a : Datos p r v (8^k*t)) (g : 0<t) (l : H<r+3*k) :
    ¬BajaPropia (2*p+1) H := by
  rintro ⟨s,j,⟨i,f,b⟩,q,y⟩
  apply Nat.not_lt_of_ge (marca q _) y
  by_cases e : i<r
  · exact antes a e b
  obtain ⟨m,w⟩ := Nat.exists_eq_add_of_le (by omega : r≤i)
  rw [w,sumar,entrada a] at b
  exact (BloquesCodigo.recorrer g (rangos a).2.1 (inicial a)).2 m _ (by omega) b

theorem superior (a : Datos p r v (8^k*t)) (g : 0<t)
    (d : 3^(2*k+1)*t=4^(k+16)*u+1) (l : r+3*k≤H) :
    BajaPropia (2*p+1) H := by
  obtain ⟨s,j,b,q,y⟩ := conseguir g (rangos a).2.2 d
  refine ⟨s,j,⟨_,l,?_⟩,q,y⟩
  rw [sumar,entrada a,(BloquesCodigo.recorrer g (rangos a).2.1 (inicial a)).1]
  exact b

theorem fecha (D M : Nat) :
    ∃ p, M≤p ∧ Elegido (2*p+1) ∧ ∀ H, BajaPropia (2*p+1) H ↔ D≤H := by
  obtain ⟨p,t,v,u,h,e,a,d⟩ := parametros (D/3) (D%3) M (by omega)
  refine ⟨p,h,elegido a,?_⟩
  intro H
  constructor
  · intro w
    exact Nat.le_of_not_gt (fun l => inferior a (by omega) (by omega) w)
  intro l
  exact superior a (by omega) d (by omega)

theorem sinConstante (H M : Nat) :
    ∃ p, M≤p ∧ Elegido (2*p+1) ∧ ¬BajaPropia (2*p+1) H ∧ BajaPropia (2*p+1) (H+1) := by
  obtain ⟨p,h,k,q⟩ := fecha (H+1) M
  exact ⟨p,h,k,fun y => Nat.not_succ_le_self H ((q H).mp y),(q _).mpr (Nat.le_refl _)⟩
end FechaElegida
#print axioms FechaElegida.inferior
#print axioms FechaElegida.superior
#print axioms FechaElegida.fecha
#print axioms FechaElegida.sinConstante
