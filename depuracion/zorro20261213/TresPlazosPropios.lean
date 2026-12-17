/- Fijar la primera fecha propia y, a la vez, la primera fecha de la red
   entre uno y tres. El límite de índices se mantiene en p+1. -/
import RedDosFechas
import FechaConAtajo
namespace TresPlazosPropios
open Salidas TerminalesHuella EntrarBloques BloquesCodigo InduccionImpares
open PrimerCodigo CruceHojasAltas RedDosFechas

def Primeras (p E D : Nat) :=
  (∀ H, Menor (2*p+1) (p+1) H ↔ E≤H) ∧
  (∀ H, BajaPropia (2*p+1) H ↔ D≤H)

theorem previas {p r v k a H : Nat} (d : Datos p r v (8^k*a)) (g : 0<a)
    (e : H<r+3*k) : Altas p H := by
  rintro s ⟨i,h,y⟩
  have b : Hoja (iterar i (origen (2*p+1))) s := by
    rw [origenDerecho,show 9*(9*p+2)+2=81*p+20 by omega]
    exact y
  by_cases q : i<r
  · have := antes d q b
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r≤i)
  rw [sumar,entrada d] at b
  have := (recorrer g (rangos d).2.1 (inicial d)).2 t s (by omega) b
  omega

theorem elegir (D M p₀ c : Nat) : ∃ p, M≤p ∧ Elegido (2*p+1) ∧
    (∃ m, p=p₀+3^c*m) ∧ (∀ H, H<D → Altas p H) ∧
    ∀ H, BajaPropia (2*p+1) H ↔ D≤H := by
  obtain ⟨p,t,v,u,h,e,d,z,q⟩ := ParametrosCodigo.progresion (D/3) (D%3) M p₀ c (by omega)
  refine ⟨p,h,elegido d,q,fun H y => previas d (by omega) (by omega),?_⟩
  intro H
  constructor
  · intro w
    exact Nat.le_of_not_gt (fun l => FechaElegida.inferior d (by omega) (by omega) w)
  intro l
  exact FechaElegida.superior d (by omega) z (by omega)

theorem dos (D M : Nat) (h : 2≤D) :
    ∃ p, M≤p ∧ Elegido (2*p+1) ∧ Primeras p 2 D := by
  obtain ⟨p,y,w,⟨m,k⟩,g,b⟩ := elegir D M 8 4
  refine ⟨p,y,w,?_,b⟩
  intro H
  constructor
  · intro c
    by_cases u : H<2
    · have r := necesario (g H (by omega)) (by omega) c
      unfold Clase at r
      omega
    omega
  exact fun u => suficiente (Or.inr ⟨u,Or.inl (by omega)⟩)

theorem tres (D M : Nat) (h : 3≤D) :
    ∃ p, M≤p ∧ Elegido (2*p+1) ∧ Primeras p 3 D := by
  obtain ⟨p,y,w,⟨m,k⟩,g,b⟩ := elegir D M 164 5
  refine ⟨p,y,w,?_,b⟩
  intro H
  constructor
  · intro c
    by_cases u : H<3
    · have r := necesario (g H (by omega)) (by omega) c
      unfold Clase at r
      omega
    omega
  intro u
  have v : AtajoDerecho.Enlace 164 2 43 := ⟨73,by decide,by decide⟩
  rw [k]
  exact AtajoDerecho.atajo (FechaConAtajo.desplazar v m) (by omega) u

theorem simultaneas (E D M : Nat) (a : 1≤E) (b : E≤3) (c : E≤D) :
    ∃ p, M≤p ∧ Elegido (2*p+1) ∧ Primeras p E D := by
  rcases (show E=1 ∨ E=2 ∨ E=3 by omega) with rfl|rfl|rfl
  · exact FechaConAtajo.unPaso D M c
  · exact dos D M c
  exact tres D M c

end TresPlazosPropios
#print axioms TresPlazosPropios.previas
#print axioms TresPlazosPropios.elegir
#print axioms TresPlazosPropios.dos
#print axioms TresPlazosPropios.tres
#print axioms TresPlazosPropios.simultaneas
