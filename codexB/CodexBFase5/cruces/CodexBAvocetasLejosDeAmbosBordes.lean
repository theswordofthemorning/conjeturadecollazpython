import CodexBAvocetasInstalarUnDestino

/- Codex B · R714 · Avocetas. Dos desigualdades estrictas en la fecha temprana excluyen toda la familia de ventanas locales, con independencia del exponente elegido. -/
namespace CodexBAvocetasLejosDeAmbosBordes
open Salidas (iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasFilaDeUves (N V)
open CodexBAvocetasDosBordes (W Ventana suma)
open CodexBAvocetasInstalarUnDestino (ancho)
open CodexBAvocetasReflejo (retro simultanea)
open CodexBAvocetasTodasLasExcepciones (refleja)
open CodexBAvocetasLevantarElReflejo (partir)
open CodexBAvocetasColumnasVisibles (Visible alternativas dos)
open CodexBAvocetasReducirExcepciones (baja)
open CodexBTrazo (Trazo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso CodexBAvocetasReflejo.retro

variable {i j g y w : ℕ}

theorem rama (t : Trazo j w (V i) y) (g p : ℕ) :
    iterar j (N (j+g) i p)=y+ancho g w*p := by
  rw [N,CodexBAvocetasDosFases.descompone,pow_add,mul_assoc,(alzar ..).1]
  rw [V] at t
  rw [t.1,t.2,ancho]
  ring

theorem complemento (t : Trazo j w (V i) y) (l : i<2^(j+g)) :
    y+retro j (W (2^(j+g)-1-i))=ancho g w := by
  have f := suma (refleja l)
  rw [show 2^(j+g+1)*9=2^j*(2^g*18) by rw [pow_succ,pow_add];ring] at f
  have u := simultanea f
  rw [t.1,t.2,mul_comm (3^w)] at u
  exact u

theorem interior (t : Trazo j w (V i) y) (l : i<2^(j+g)) (a : 2^(g+1)<y)
    (b : y+2^(g+1)<ancho g w) : ¬Visible (j+g) i := by
  rw [alternativas l]
  rintro (h|h)
  · rw [add_assoc,sumar,t.1] at h
    have r := CodexBAvocetasDemora.baja (g+1) y
    rw [h,mul_one] at r
    omega
  have v := h.1
  rw [add_assoc,(partir ..).1] at v
  have r := baja (g+1) (retro j (W (2^(j+g)-1-i)))
  rw [v,mul_one] at r
  have u := complemento t l
  omega

end CodexBAvocetasLejosDeAmbosBordes
#print axioms CodexBAvocetasLejosDeAmbosBordes.rama
#print axioms CodexBAvocetasLejosDeAmbosBordes.complemento
#print axioms CodexBAvocetasLejosDeAmbosBordes.interior
