/- Una sola componente a un corte fijo. Los pasos hacia la raíz
   transportan la conexión, sin sumar sus tiempos al plazo de la red. -/
import RedSinPlazo
import PendienteInterior
import RaicesConos

namespace TrasladoCono
open Salidas Copa RaicesGrafo TerminalesHuella RedHuellas IndiceOnce.Conos

variable {L H a b n y : Nat}

def Enlace (L H y a : Nat) :=
  ∀ x, Dentro L H x a → Red L H x y

theorem inicial (g : y%9=2) (l : y<9*L+2) : Enlace L H y y := by
  intro x r
  obtain ⟨s,p⟩ := hay (a:=y) (by omega)
  exact .unir (r _ p) (.vuelta (.hoja (l:=y/9) (by omega) (.inl (by omega))
    ⟨0,Nat.zero_le _,p⟩))

theorem pasoAtras (e : Enlace L H y a) (g : 0<b)
    (h : T b=a) (l : 16*a<9*L+2) : Enlace L H y b := by
  intro x p
  apply e
  rw [← h]
  exact RedSinPlazo.siguiente p g (fun _ => by rw [h]; exact l)

theorem cuatro (e : Enlace L H y a) (g : 0<a)
    (l : 16*(2*a)<9*L+2) : Enlace L H y (4*a) :=
  pasoAtras (b:=4*a) (pasoAtras (b:=2*a) e (by omega) (paso _ (by omega)) (by omega))
    (by omega) (paso _ (by omega)) l

theorem ramas (e : Enlace L H y a) (h : Raiz a)
    (l : 16*(4*a)<9*L+2) : Enlace L H y (4*a) ∧ Enlace L H y (Hija a) := by
  have g := h.1
  have t := cuatro e g (by omega)
  refine ⟨t,?_⟩
  by_cases z : a%9=5
  · simpa [Hija,z] using t
  have b := (hijas h).2.1.1
  rcases (pasos h z).2 with ⟨_,p,q⟩|⟨_,p⟩
  · exact pasoAtras (pasoAtras e (by omega) q (by omega)) b p (by omega)
  exact pasoAtras e b p (by omega)

/- Toma una entrada no periódica incluso si y pertenece a un ciclo. -/
theorem raiz (g : y%9=2) (l : 16*(4*y)<9*L+2) :
    ∃ a, Raiz a ∧ 3*a≤8*y ∧ Enlace L H y a := by
  let u := (2*y-1)/3
  let v := (8*y-1)/3
  have r : IndiceOnce.Semillas.Previa y u := ⟨by unfold u; omega,0,by unfold u; omega⟩
  have s : IndiceOnce.Semillas.Previa y v := ⟨by unfold v; omega,2,by unfold v; omega⟩
  have f : T u=y := paso _ (by unfold u; omega)
  have j : T v=4*y := paso _ (by unfold v; omega)
  have e : Enlace L H y y := inicial g (by omega)
  by_cases p : Visita y u
  · have t : ¬Visita y v := fun z => (show u≠v by unfold u v; omega) (unica r s p z)
    have b := volver (y:=y) (u:=v) ⟨⟨by unfold v; omega,s.1,by unfold v; omega⟩,s,t⟩
    exact ⟨v,⟨by unfold v; omega,by unfold v; omega,b⟩,by unfold v; omega,
      pasoAtras (cuatro e (by omega) (by omega)) (by unfold v; omega) j l⟩
  have b := volver (y:=y) (u:=u) ⟨⟨by unfold u; omega,r.1,by unfold u; omega⟩,r,p⟩
  have w : T (2*u)=u := paso _ (by omega)
  have t : iterar 1 (2*u)=u := w
  have o : 0<u := by unfold u; omega
  exact ⟨2*u,⟨by omega,by unfold u; omega,anterior b t⟩,by unfold u; omega,
    pasoAtras (pasoAtras e o f (by omega)) (by omega) w (by unfold u; omega)⟩

end TrasladoCono
#print axioms TrasladoCono.inicial
#print axioms TrasladoCono.pasoAtras
#print axioms TrasladoCono.cuatro
#print axioms TrasladoCono.ramas
#print axioms TrasladoCono.raiz
