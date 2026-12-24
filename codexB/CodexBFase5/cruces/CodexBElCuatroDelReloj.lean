import CodexBLaParidadQueFaltaba

/- Codex B · R330. Clasificación de todas las sumas lineales de relojes recuperables con un valor por cifra y una corrección por tipo. -/
namespace CodexBElCuatroDelReloj
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBCincoLetras (lee pos tabla inicio fin)
open CodexBOchoFilas (origen concreta impares)
open CodexBPalabrasDeCincoLetras (pasos avanza)
open CodexBUltimoTipoSuficiente (Filas exacta relojes)
open Salidas (iterar sumar T)
open Reinicios (peso)
open CodexBCincoLetras (Fila tipo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {R : Type*} [CommRing R] {a b : R} {u f : ℕ → R}
set_option maxHeartbeats 1750000

def Local (a b : R) (u f : ℕ → R) :=
  ∀ e : Fila, (tabla e).pasos*a+(tabla e).unos*b+u (tabla e).fin =
    f (pos (tabla e).letra)+u (tipo (tabla e).letra)

theorem clasifica : Local a b u f ↔
    b=a ∧ 4*a=0 ∧ u 8=u 2+a ∧ f 0=3*a ∧ f 1=a ∧ f 2=2*a ∧ f 3=a := by
  constructor
  · intro h
    have s := h .a2
    have t := h .a8
    have l := h .c2
    have m := h .c8
    have w := h .d8
    have p := h .b8
    have q := h .e2
    norm_num [tabla,tipo,pos] at s t l m w p q
    have g : u 8=u 2+a := by linear_combination t-s
    have e : b=a := by linear_combination l-m+g
    have c : 4*a=0 := by linear_combination p-q-2*g-e
    refine ⟨e,c,g,?_,?_,?_,?_⟩
    · linear_combination e-s
    · linear_combination e+c-l
    · linear_combination e-w
    linear_combination -q-g
  rintro ⟨rfl,c,g,i,j,k,z⟩ e
  cases e <;> norm_num [tabla,tipo,pos,g,i,j,k,z] <;> first | ring1 | linear_combination c

theorem posible : (∃ u f, Local a b u f) ↔ b=a ∧ 4*a=0 := by
  constructor
  · rintro ⟨u,f,h⟩
    exact ⟨(clasifica.mp h).1,(clasifica.mp h).2.1⟩
  rintro ⟨e,c⟩
  refine ⟨fun n=>if n=8 then a else 0,fun d=>if d=0 then 3*a else if d=2 then 2*a else a,
    clasifica.mpr ⟨e,c,?_,?_,?_,?_,?_⟩⟩ <;> simp

end CodexBElCuatroDelReloj
#print axioms CodexBElCuatroDelReloj.clasifica
#print axioms CodexBElCuatroDelReloj.posible
