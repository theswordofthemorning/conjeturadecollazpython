import CodexBAlturasCerradas

/- Codex B · Un circuito de hasta 81 enlaces con altura neta
   distinta de cero ya resuelve a todos sus viajeros. Se usa
   el certificado previo sobre 5947 pasos del mapa clásico. -/
namespace CodexBOchentaYUnEnlaces
open Salidas (T iterar sumar)
open Reinicios (peso)
open IgualdadIdentitaria (Identicos identicos_trans)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBCartografia
open CodexBAlturasCerradas (igual_primero)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z h w i j n : ℕ} {u v : Coordenadas}

theorem breve (p : 0<z) (a : 0<h) (b : h≤3645) (g : iterar h z=z) :
    Identicos z 1 := by
  have q := BasesPadres.cota h z
  rw [g] at q
  have r : 3^peso h z≤2^h := Nat.le_of_mul_le_mul_right q p
  have l : peso h z<2300 := by
    by_contra! t
    have c := (Nat.pow_le_pow_right (by decide : 0<3) t).trans
      (r.trans (Nat.pow_le_pow_right (by decide) b))
    exact c.not_gt (by decide +kernel)
  have m : z≤4 := by
    by_contra! t
    exact CodexBRetorno5947.sin_retorno (k:=h+peso h z) t (by omega) (by omega)
      (by rw [CodexBUveReal.atajo,g])
  apply (igual_primero _).mpr
  rcases (show z=1 ∨ z=2 ∨ z=3 ∨ z=4 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide +kernel⟩
  · exact ⟨1,by decide +kernel⟩
  · exact ⟨5,by decide +kernel⟩
  exact ⟨2,by decide +kernel⟩

theorem corto (p : viajero x) (a : Ruta (ventana 45) x x n u)
    (l : n≤81) (d : 0<u.1) : Identicos x 1 := by
  obtain ⟨s,h,b,k,e,_⟩ := circuito a d
  have q := BasesPadres.positivo s x (by have := grande p;omega)
  have f : Identicos x (iterar s x) :=
    (CodexBIdentidad.shortcut _ _).mpr ⟨s,0,by rw [iterar]⟩
  exact identicos_trans f (breve q b (by omega) e)

theorem detecta (p : viajero x) (a : Ruta (ventana 45) x x n u)
    (l : n≤81) (d : u.1≠0) : Identicos x 1 := by
  rcases lt_or_gt_of_ne d with t|t
  · exact corto p (revierte a) l (by simpa)
  exact corto p a l t

theorem fuerza {m : ℕ} (p : viajero x) (g : ¬Identicos x 1)
    (a : Ruta (ventana 45) x y n u) (b : Ruta (ventana 45) x y m v)
    (l : n+m≤81) : u=v := by
  have r := pega a (revierte b)
  have e : (u + -v).1=0 := by
    by_contra! f
    exact g (detecta p r l f)
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact (CodexBAlturasCerradas.desvia p ⟨_,r⟩).mp e

theorem triangulo {q : Coordenadas} (p : viajero x) (g : ¬Identicos x 1)
    (a : enlace (ventana 45) x y u) (b : enlace (ventana 45) y z v)
    (c : enlace (ventana 45) x z q) : u+v=q :=
  fuerza p g (pega (camino a) (camino b)) (camino c) (by decide)

end CodexBOchentaYUnEnlaces
#print axioms CodexBOchentaYUnEnlaces.breve
#print axioms CodexBOchentaYUnEnlaces.detecta
#print axioms CodexBOchentaYUnEnlaces.fuerza
#print axioms CodexBOchentaYUnEnlaces.triangulo
